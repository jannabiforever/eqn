use std::collections::BTreeMap;
use std::num::NonZeroUsize;
use std::ops::{Add, Mul, Neg};

use eqn_core::op::BinaryOperator;
use eqn_core::quotient::{Congruence, NormalForm, Quotient};
use eqn_core::set::{N, Z};
use num_integer::Integer;

mod modular_gcd;

use modular_gcd::ModularGcd;

use crate::field::SquareRoot;
use crate::field::fraction::{Frac, FracAdd, FracMul, Fraction};
use crate::ring::domain::{
    EuclideanDomain, Factorization, IntegralDomain, ResidueSystem, UniqueFactorizationDomain,
};
use crate::ring::ideal::Ideal;
use crate::ring::quotient::QuotientRing;

/// Addition of natural numbers.
#[derive(BinaryOperator)]
#[operator(domain = N, symbol = "+", apply = Add::add, identity = N::ZERO, associative, commutative)]
pub struct NAdd;

/// Multiplication of natural numbers.
#[derive(BinaryOperator)]
#[operator(domain = N, symbol = "*", apply = Mul::mul, identity = N::from(1u8), associative, commutative)]
pub struct NMul;

/// The rational numbers, the field of fractions of the integers.
pub type Q = Frac<(ZAdd, ZMul)>;

/// Addition of rational numbers.
pub type QAdd = FracAdd<(ZAdd, ZMul)>;

/// Multiplication of rational numbers.
pub type QMul = FracMul<(ZAdd, ZMul)>;

/// The square root of a rational number that is the square of one.
impl SquareRoot for Q {
    fn square_root(&self) -> Option<Q> {
        let fraction = self.clone().into_representative();
        let (numerator, denominator) = (fraction.numerator(), fraction.denominator());
        if *numerator < Z::from(0) {
            return None;
        }
        let (n, d) = (numerator.sqrt(), denominator.sqrt());
        (&n * &n == *numerator && &d * &d == *denominator)
            .then(|| Quotient::new(Fraction::new(n, d)))
    }
}

/// Addition of integers.
#[derive(BinaryOperator)]
#[operator(domain = Z, symbol = "+", apply = Add::add, identity = Z::ZERO, inverse = Neg::neg, inverse_symbol = "-", associative, commutative)]
pub struct ZAdd;

/// Multiplication of integers.
#[derive(BinaryOperator)]
#[operator(domain = Z, symbol = "*", apply = Mul::mul, identity = Z::from(1), associative, commutative)]
pub struct ZMul;

/// The integers are normalized to be nonnegative.
impl IntegralDomain for (ZAdd, ZMul) {
    fn normal_unit(a: &Z) -> Z {
        if *a < Z::ZERO {
            Z::from(-1)
        } else {
            Z::from(1)
        }
    }

    fn normalize(a: Z) -> Z {
        if a < Z::ZERO { -a } else { a }
    }
}

/// The integers are Euclidean with the absolute value as their norm, and
/// divide with the quotient rounded toward zero.
impl EuclideanDomain for (ZAdd, ZMul) {
    fn norm(a: &Z) -> N {
        a.magnitude().clone()
    }

    fn div_rem(a: Z, b: &Z) -> (Z, Z) {
        Integer::div_rem(&a, b)
    }

    fn fast_gcd(a: Z, b: Z) -> Z {
        Z::from(LehmerGcd::gcd(a.into_parts().1, b.into_parts().1))
    }

    fn fast_polynomial_gcd(a: &[Z], b: &[Z]) -> Option<Vec<Z>> {
        Some(ModularGcd::of(a, b))
    }

    fn remainder(a: Z, b: &Z) -> Z {
        a % b
    }

    fn quotient(a: Z, b: &Z) -> Z {
        a / b
    }
}

/// The greatest common divisor of natural numbers by Lehmer's method.
///
/// Euclid's quotients depend only on the leading digits of the operands
/// until they become small, so the leading digits decide a run of steps at
/// the cost of word arithmetic, and one multi-digit combination applies the
/// whole run. The binary algorithm of the big-integer type spends several
/// multi-digit passes per bit instead.
struct LehmerGcd;

impl LehmerGcd {
    /// The number of leading bits of the larger operand that decide a run of
    /// quotients.
    const LEADING_BITS: u64 = 60;

    fn gcd(mut a: N, mut b: N) -> N {
        loop {
            if a < b {
                std::mem::swap(&mut a, &mut b);
            }
            if b == N::ZERO {
                return a;
            }
            if let Ok(wide) = u128::try_from(&a) {
                let narrow = u128::try_from(&b).unwrap();
                return N::from(Integer::gcd(&wide, &narrow));
            }

            let shift = a.bits() - Self::LEADING_BITS;
            let mut x = i64::try_from(&a >> shift).unwrap();
            let mut y = i64::try_from(&b >> shift).unwrap();
            let (mut ca, mut cb, mut cc, mut cd) = (1i64, 0i64, 0i64, 1i64);
            while y + cc != 0 && y + cd != 0 {
                let quotient = (x + ca) / (y + cc);
                if quotient != (x + cb) / (y + cd) {
                    break;
                }
                (ca, cc) = (cc, ca - quotient * cc);
                (cb, cd) = (cd, cb - quotient * cd);
                (x, y) = (y, x - quotient * y);
            }

            if cb == 0 {
                let remainder = &a % &b;
                (a, b) = (b, remainder);
            } else {
                let (a_int, b_int) = (Z::from(a), Z::from(b));
                let combined_a = &a_int * ca + &b_int * cb;
                let combined_b = &a_int * cc + &b_int * cd;
                a = N::try_from(combined_a).unwrap();
                b = N::try_from(combined_b).unwrap();
            }
        }
    }
}

/// The chosen residues of the integers modulo `b` are `0, 1, \dots,
/// |b| - 1`.
impl ResidueSystem for (ZAdd, ZMul) {
    fn div_residue(a: Z, b: &Z) -> (Z, Z) {
        let unit = Self::normal_unit(b);
        let (quotient, residue) = a.div_mod_floor(&(&unit * b));
        (unit * quotient, residue)
    }
}

/// The integers factor into a sign and powers of positive primes.
impl UniqueFactorizationDomain for (ZAdd, ZMul) {
    fn factor(a: Z) -> Factorization<Self> {
        assert!(a != Z::ZERO, "zero has no factorization");
        let unit = Self::normal_unit(&a);
        let mut primes = BTreeMap::new();
        let mut rest = a.magnitude().clone();

        for divisor in (2u32..PrimeSplitting::TRIAL_BOUND).map(N::from) {
            if &divisor * &divisor > rest {
                break;
            }
            while &rest % &divisor == N::ZERO {
                rest /= &divisor;
                *primes.entry(Z::from(divisor.clone())).or_insert(0usize) += 1;
            }
        }

        let mut pending = Vec::from_iter((rest > N::from(1u8)).then_some(rest));
        while let Some(n) = pending.pop() {
            if PrimeSplitting::is_prime(&n) {
                *primes.entry(Z::from(n)).or_insert(0) += 1;
            } else {
                let divisor = PrimeSplitting::divisor(&n);
                pending.push(&n / &divisor);
                pending.push(divisor);
            }
        }

        Factorization {
            unit: Z::from(unit),
            factors: primes
                .into_iter()
                .filter_map(|(prime, multiplicity)| Some((prime, NonZeroUsize::new(multiplicity)?)))
                .collect(),
        }
    }
}

/// Primality and splitting of natural numbers with no factor below
/// `TRIAL_BOUND`.
struct PrimeSplitting;

impl PrimeSplitting {
    const TRIAL_BOUND: u32 = 1000;

    /// The first twenty primes, the Miller-Rabin bases.
    const BASES: [u32; 20] = [
        2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
    ];

    /// Whether `n > 1` is a strong probable prime to every base in `BASES`.
    ///
    /// TODO: a proven primality test. Passing the first thirteen prime bases
    /// proves primality below `3.3 * 10^{24}`; above that a strong
    /// pseudoprime to all twenty bases would be reported prime.
    fn is_prime(n: &N) -> bool {
        let one = N::from(1u8);
        if *n <= one {
            return false;
        }
        if Self::BASES.iter().any(|&base| N::from(base) == *n) {
            return true;
        }
        if n.is_even() {
            return false;
        }

        let n_minus_one = n - &one;
        let twos = n_minus_one.trailing_zeros().unwrap_or(0);
        let odd = &n_minus_one >> twos;
        Self::BASES.iter().all(|&base| {
            let mut x = N::from(base).modpow(&odd, n);
            if x == one || x == n_minus_one {
                return true;
            }
            for _ in 1..twos {
                x = &x * &x % n;
                if x == n_minus_one {
                    return true;
                }
            }
            false
        })
    }

    /// A proper divisor of the odd composite `n`, by Pollard's rho method with
    /// Brent's cycle detection on `x \mapsto x^2 + c`, trying `c = 1, 2, ...`
    /// until one splits `n`.
    fn divisor(n: &N) -> N {
        let one = N::from(1u8);
        (1u32..)
            .find_map(|c| {
                let c = N::from(c);
                let step = |x: &N| (x * x + &c) % n;
                let (mut power, mut length) = (1usize, 0usize);
                let (mut tortoise, mut hare) = (N::from(2u8), step(&N::from(2u8)));
                loop {
                    let difference = if hare > tortoise {
                        &hare - &tortoise
                    } else {
                        &tortoise - &hare
                    };
                    let divisor = difference.gcd(n);
                    if divisor == *n {
                        return None;
                    }
                    if divisor != one {
                        return Some(divisor);
                    }
                    if power == length {
                        tortoise = hare.clone();
                        power *= 2;
                        length = 0;
                    }
                    hare = step(&hare);
                    length += 1;
                }
            })
            .expect("some c splits every odd composite")
    }
}

// ================================================================================
// Integers modulo n
// ================================================================================

/// The ideal `n\mathbb{Z}` of the integers, for `n \ge 1`. A class is held
/// by its representative in `[0, n)`.
pub struct IntegerMultiples<const M: u64>;

impl<const M: u64> IntegerMultiples<M> {
    /// The hypothesis `n \ge 1`. The zero ideal is not presented this way:
    /// its quotient is the integers themselves.
    const POSITIVE: () = assert!(M >= 1, "the modulus of a residue class is positive");
}

impl<const M: u64> NormalForm<Z> for IntegerMultiples<M> {
    fn reduce(element: Z) -> Z {
        let () = Self::POSITIVE;
        element.mod_floor(&Z::from(M))
    }
}

impl<const M: u64> Congruence<ZAdd> for IntegerMultiples<M> {}
impl<const M: u64> Congruence<ZMul> for IntegerMultiples<M> {}

impl<const M: u64> Ideal for IntegerMultiples<M> {
    type Ring = (ZAdd, ZMul);
}

/// The residue classes of the integers modulo `n`, the set
/// `\mathbb{Z} / n\mathbb{Z}`.
pub type Zn<const M: u64> = Quotient<Z, IntegerMultiples<M>>;

/// The ring `\mathbb{Z} / n\mathbb{Z}`. It is a field exactly when `n` is
/// prime, and has zero divisors when `n` is composite.
pub type IntegersModulo<const M: u64> = QuotientRing<IntegerMultiples<M>>;

#[cfg(test)]
mod tests {
    use eqn_core::op::{Associative, Commutative, Identity, Inverse};

    use super::*;
    use crate::field::fraction::Fraction;
    use crate::ring::{Ring, SemiRing};

    /// `a, b, c` drawn from each domain, wide enough to leave the machine
    /// words behind.
    fn naturals() -> [N; 4] {
        [
            N::ZERO,
            N::from(1u8),
            N::from(7u8),
            N::from(2u8).pow(100) + N::from(3u8),
        ]
    }

    fn integers() -> [Z; 5] {
        [
            Z::ZERO,
            Z::from(1),
            Z::from(-7),
            Z::from(2).pow(100),
            -Z::from(3).pow(80),
        ]
    }

    #[test]
    fn integer_remainder_quotient_and_normalization_agree_with_their_definitions() {
        type Integers = (ZAdd, ZMul);
        for a in integers() {
            assert_eq!(
                Integers::normalize(a.clone()),
                ZMul::apply(Integers::normal_unit(&a), a.clone())
            );
            for b in integers().into_iter().filter(|b| *b != Z::ZERO) {
                let (quotient, remainder) = Integers::div_rem(a.clone(), &b);
                assert_eq!(Integers::quotient(a.clone(), &b), quotient);
                assert_eq!(Integers::remainder(a.clone(), &b), remainder);
            }
        }
    }

    #[test]
    fn integer_gcd_agrees_with_repeated_division() {
        type Integers = (ZAdd, ZMul);
        for a in integers() {
            for b in integers() {
                let (mut x, mut y) = (a.clone(), b.clone());
                while y != Z::ZERO {
                    let remainder = &x % &y;
                    x = y;
                    y = remainder;
                }
                assert_eq!(
                    Integers::fast_gcd(a.clone(), b.clone()),
                    Integers::normalize(x)
                );
            }
        }
    }

    #[test]
    fn integer_gcd_of_wide_operands_agrees_with_the_gcd_of_the_big_integer_type() {
        type Integers = (ZAdd, ZMul);
        let mut state = 0x9e37_79b9_7f4a_7c15u64;
        let mut limbs = |count: usize| {
            (0..count).fold(N::ZERO, |acc, _| {
                state = state
                    .wrapping_mul(6364136223846793005)
                    .wrapping_add(1442695040888963407);
                (acc << 64u32) + N::from(state ^ (state >> 29))
            })
        };
        for (left, right, shared) in (0..400).map(|i| (1 + i % 9, 1 + (i / 3) % 9, i % 4)) {
            let common = limbs(shared);
            let a = Z::from(limbs(left) * (&common + 1u8));
            let b = Z::from(limbs(right) * (&common + 1u8));
            for (a, b) in [
                (a.clone(), b.clone()),
                (-&a, b.clone()),
                (a.clone(), Z::ZERO),
            ] {
                assert_eq!(
                    Integers::fast_gcd(a.clone(), b.clone()),
                    Integer::gcd(&a, &b)
                );
            }
        }
    }

    fn rationals() -> [Q; 5] {
        [
            QAdd::identity(),
            QMul::identity(),
            Q::new(Fraction::new(Z::from(-3), Z::from(4))),
            Q::new(Fraction::new(Z::from(1), Z::from(2).pow(100))),
            Q::new(Fraction::new(Z::from(3).pow(80), Z::from(7))),
        ]
    }

    /// Checks associativity, commutativity and the identity law of `Op` on
    /// every triple drawn from `elements`.
    fn assert_commutative_monoid_laws<Op>(elements: &[Op::Domain])
    where
        Op: BinaryOperator + Associative + Commutative + Identity,
    {
        for a in elements {
            assert_eq!(Op::apply(a.clone(), Op::identity()), *a);
            assert_eq!(Op::apply(Op::identity(), a.clone()), *a);

            for b in elements {
                assert_eq!(
                    Op::apply(a.clone(), b.clone()),
                    Op::apply(b.clone(), a.clone())
                );

                for c in elements {
                    assert_eq!(
                        Op::apply(Op::apply(a.clone(), b.clone()), c.clone()),
                        Op::apply(a.clone(), Op::apply(b.clone(), c.clone()))
                    );
                }
            }
        }
    }

    /// Checks that `inverse` undoes `Op` on both sides.
    fn assert_inverse_law<Op: Inverse>(elements: &[Op::Domain]) {
        for a in elements {
            assert_eq!(Op::apply(a.clone(), Op::inverse(a.clone())), Op::identity());
            assert_eq!(Op::apply(Op::inverse(a.clone()), a.clone()), Op::identity());
        }
    }

    #[test]
    fn natural_addition_and_multiplication_are_commutative_monoids() {
        assert_commutative_monoid_laws::<NAdd>(&naturals());
        assert_commutative_monoid_laws::<NMul>(&naturals());
    }

    #[test]
    fn integer_addition_and_multiplication_are_commutative_monoids() {
        assert_commutative_monoid_laws::<ZAdd>(&integers());
        assert_commutative_monoid_laws::<ZMul>(&integers());
    }

    #[test]
    fn rational_addition_and_multiplication_are_commutative_monoids() {
        assert_commutative_monoid_laws::<QAdd>(&rationals());
        assert_commutative_monoid_laws::<QMul>(&rationals());
    }

    #[test]
    fn negation_inverts_addition_and_reciprocal_inverts_multiplication() {
        assert_inverse_law::<ZAdd>(&integers());
        assert_inverse_law::<QAdd>(&rationals());
        assert_inverse_law::<QMul>(&rationals()[1..]);
    }

    #[test]
    fn multiplication_distributes_over_addition() {
        for a in &rationals() {
            for b in &rationals() {
                for c in &rationals() {
                    assert_eq!(
                        QMul::apply(a.clone(), QAdd::apply(b.clone(), c.clone())),
                        QAdd::apply(
                            QMul::apply(a.clone(), b.clone()),
                            QMul::apply(a.clone(), c.clone())
                        )
                    );
                }
            }
        }
    }

    #[test]
    fn residues_modulo_twelve_satisfy_the_ring_laws() {
        let class = |value: i64| Zn::<12>::new(Z::from(value));
        type R = IntegersModulo<12>;

        for a in -13..13 {
            assert_eq!(class(a), class(a + 12));
            assert_eq!(R::add(class(a), R::negate(class(a))), R::zero());
            for b in -13..13 {
                assert_eq!(R::add(class(a), class(b)), class(a + b));
                assert_eq!(R::multiply(class(a), class(b)), class(a * b));
                assert_eq!(
                    R::multiply(class(a), class(b)),
                    R::multiply(class(b), class(a))
                );
                for c in [0, 1, 5, 11] {
                    assert_eq!(
                        R::multiply(class(a), R::add(class(b), class(c))),
                        R::add(
                            R::multiply(class(a), class(b)),
                            R::multiply(class(a), class(c))
                        )
                    );
                }
            }
        }
    }

    #[test]
    fn a_composite_modulus_has_zero_divisors() {
        let class = |value: i64| Zn::<12>::new(Z::from(value));
        assert_eq!(IntegersModulo::<12>::multiply(class(3), class(4)), class(0));
        assert_ne!(class(3), class(0));
        assert_ne!(class(4), class(0));
    }
}
