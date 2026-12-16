#[cfg(verus_only)]
use vstd::arithmetic::div_mod::{
    lemma_add_mod_noop, lemma_add_mod_noop_right, lemma_fundamental_div_mod, lemma_mod_bound,
    lemma_mod_multiples_vanish, lemma_mul_mod_noop_left, lemma_mul_mod_noop_right, lemma_small_mod,
};
#[cfg(verus_only)]
use vstd::arithmetic::mul::{
    lemma_mul_is_associative, lemma_mul_is_commutative, lemma_mul_is_distributive_add,
};
use vstd::prelude::*;

use crate::monoid::ComputableMonoid;
use crate::op::{
    Associative, BinaryOperator, Commutative, DistributesOver, Identity, Inverse, Set,
};

verus! {

/// A residue modulo the prime `P`.
#[derive(Clone, Copy)]
pub struct Fp<const P: u64> {
    pub value: u64,
}

/// A residue is held by its least nonnegative representative, and there
/// are residues only when `P` is prime.
impl<const P: u64> Set for Fp<P> {
    open spec fn is_element(self) -> bool {
        Self::characteristic_is_prime() && self.value < P
    }
}

impl<const P: u64> Fp<P> {
    /// The primality hypothesis on `P`.
    pub open spec fn characteristic_is_prime() -> bool {
        P >= 2 && forall|d: int| 2 <= d < P ==> #[trigger] ((P as int) % d) != 0
    }

    /// The residue of the integer `n`.
    pub open spec fn class_of(n: int) -> Self {
        Fp { value: (n % (P as int)) as u64 }
    }

    /// The residue of an integer is an element.
    pub proof fn class_is_an_element(n: int)
        requires
            Self::characteristic_is_prime(),
        ensures
            Self::class_of(n).is_element(),
            Self::class_of(n).value == n % (P as int),
    {
        lemma_mod_bound(n, P as int);
    }

    /// A proper divisor `d` of `n` at or above a bound whose square exceeds
    /// `n` has a cofactor below the bound.
    proof fn cofactor_lies_below_the_bound(n: int, d: int, bound: int)
        requires
            2 <= bound <= d < n,
            n % d == 0,
            n / bound < bound,
        ensures
            2 <= n / d < bound,
            n % (n / d) == 0,
    {
        let q = n / d;
        lemma_fundamental_div_mod(n, d);
        lemma_fundamental_div_mod(n, bound);
        lemma_mod_bound(n, bound);
        assert(n == d * q);
        assert(q >= 2) by (nonlinear_arith)
            requires
                n == d * q,
                2 <= d < n,
        ;
        assert(q < bound) by (nonlinear_arith)
            requires
                n == d * q,
                n == bound * (n / bound) + (n % bound),
                0 <= n % bound < bound,
                n / bound < bound,
                2 <= bound <= d,
        ;
        assert(n % q == 0) by {
            lemma_mul_is_commutative(d, q);
            lemma_mod_multiples_vanish(d, 0, q);
            lemma_small_mod(0, q as nat);
        }
    }

    /// Whether `P` is prime, by trial division.
    pub const fn is_valid() -> (out: bool)
        ensures
            out == Self::characteristic_is_prime(),
    {
        if P < 2 {
            return false;
        }
        let mut divisor = 2;
        while divisor <= P / divisor
            invariant
                2 <= divisor <= P,
                forall|d: int| 2 <= d < divisor ==> #[trigger] ((P as int) % d) != 0,
            decreases P - divisor,
        {
            proof {
                lemma_fundamental_div_mod(P as int, divisor as int);
                lemma_mod_bound(P as int, divisor as int);
                assert(divisor < P) by (nonlinear_arith)
                    requires
                        P == divisor * (P / divisor) + (P % divisor),
                        0 <= P % divisor,
                        2 <= divisor <= P / divisor,
                ;
            }
            if P.is_multiple_of(divisor) {
                return false;
            }
            divisor += 1;
        }
        proof {
            assert forall|d: int| 2 <= d < P implies #[trigger] ((P as int) % d) != 0 by {
                if d >= divisor && (P as int) % d == 0 {
                    Self::cofactor_lies_below_the_bound(P as int, d, divisor as int);
                }
            }
        }
        true
    }

    /// The residue `0`.
    pub const fn zero() -> (out: Self)
        ensures
            out == FpAdd::<P>::identity(),
    {
        Self { value: 0 }
    }

    /// The residue `1`.
    pub const fn one() -> (out: Self)
        ensures
            out == FpMul::<P>::identity(),
    {
        Self { value: 1 }
    }

    /// The residue of `value` modulo `P`.
    pub fn new(value: u64) -> (out: Self)
        requires
            Self::characteristic_is_prime(),
        ensures
            out == Self::class_of(value as int),
            out.is_element(),
    {
        Self { value: value % P }
    }

    /// Whether this is the residue `0`.
    pub const fn is_zero(self) -> (out: bool)
        ensures
            out == (self.value == 0),
    {
        self.value == 0
    }

    /// `self + rhs`.
    pub fn add(self, rhs: Self) -> (out: Self)
        requires
            self.is_element(),
            rhs.is_element(),
        ensures
            out == FpAdd::<P>::apply(self, rhs),
    {
        let value = (u128::from(self.value) + u128::from(rhs.value)) % u128::from(P);
        Self { value: value as u64 }
    }

    /// `-self`.
    pub fn neg(self) -> (out: Self)
        requires
            self.is_element(),
        ensures
            out == FpAdd::<P>::inverse(self),
    {
        if self.is_zero() {
            self
        } else {
            Self { value: P - self.value }
        }
    }

    /// `self * rhs`.
    pub fn product(self, rhs: Self) -> (out: Self)
        requires
            self.is_element(),
            rhs.is_element(),
        ensures
            out == FpMul::<P>::apply(self, rhs),
    {
        proof {
            assert(self.value * rhs.value <= u128::MAX) by (nonlinear_arith)
                requires
                    self.value <= u64::MAX,
                    rhs.value <= u64::MAX,
            ;
        }
        let value = (u128::from(self.value) * u128::from(rhs.value)) % u128::from(P);
        Self { value: value as u64 }
    }
}

/// Addition modulo `P`.
pub struct FpAdd<const P: u64>;

/// Multiplication modulo `P`.
pub struct FpMul<const P: u64>;

impl<const P: u64> BinaryOperator for FpAdd<P> {
    type Domain = Fp<P>;

    open spec fn apply(a: Fp<P>, b: Fp<P>) -> Fp<P> {
        Fp::class_of(a.value + b.value)
    }

    proof fn closed(a: Fp<P>, b: Fp<P>) {
        Fp::<P>::class_is_an_element(a.value + b.value);
    }
}

impl<const P: u64> Associative for FpAdd<P> {
    proof fn associative(a: Fp<P>, b: Fp<P>, c: Fp<P>) {
        let (x, y, z, p) = (a.value as int, b.value as int, c.value as int, P as int);
        Fp::<P>::class_is_an_element(x + y);
        Fp::<P>::class_is_an_element(y + z);
        lemma_add_mod_noop_right(z, x + y, p);
        lemma_add_mod_noop_right(x, y + z, p);
        assert((x + y) % p + z == z + (x + y) % p);
        assert(z + (x + y) == x + (y + z));
    }
}

impl<const P: u64> Commutative for FpAdd<P> {
    proof fn commutative(a: Fp<P>, b: Fp<P>) {
    }
}

impl<const P: u64> Identity for FpAdd<P> {
    open spec fn identity() -> Fp<P> {
        Fp { value: 0 }
    }

    proof fn identity_is_an_element(witness: Fp<P>) {
    }

    proof fn identity_is_neutral(a: Fp<P>) {
        lemma_small_mod(a.value as nat, P as nat);
    }
}

impl<const P: u64> Inverse for FpAdd<P> {
    open spec fn inverse(a: Fp<P>) -> Fp<P> {
        if a.value == 0 {
            a
        } else {
            Fp { value: (P - a.value) as u64 }
        }
    }

    proof fn inverse_cancels(a: Fp<P>) {
        if a.value == 0 {
            lemma_small_mod(0, P as nat);
        } else {
            vstd::arithmetic::div_mod::lemma_mod_self_0(P as int);
        }
    }
}

impl<const P: u64> BinaryOperator for FpMul<P> {
    type Domain = Fp<P>;

    open spec fn apply(a: Fp<P>, b: Fp<P>) -> Fp<P> {
        Fp::class_of(a.value * b.value)
    }

    proof fn closed(a: Fp<P>, b: Fp<P>) {
        Fp::<P>::class_is_an_element(a.value * b.value);
    }
}

impl<const P: u64> Associative for FpMul<P> {
    proof fn associative(a: Fp<P>, b: Fp<P>, c: Fp<P>) {
        let (x, y, z, p) = (a.value as int, b.value as int, c.value as int, P as int);
        Fp::<P>::class_is_an_element(x * y);
        Fp::<P>::class_is_an_element(y * z);
        lemma_mul_mod_noop_left(x * y, z, p);
        lemma_mul_mod_noop_right(x, y * z, p);
        lemma_mul_is_associative(x, y, z);
    }
}

impl<const P: u64> Commutative for FpMul<P> {
    proof fn commutative(a: Fp<P>, b: Fp<P>) {
        lemma_mul_is_commutative(a.value as int, b.value as int);
    }
}

impl<const P: u64> Identity for FpMul<P> {
    open spec fn identity() -> Fp<P> {
        Fp { value: 1 }
    }

    proof fn identity_is_an_element(witness: Fp<P>) {
    }

    proof fn identity_is_neutral(a: Fp<P>) {
        lemma_small_mod(a.value as nat, P as nat);
    }
}

impl<const P: u64> DistributesOver<FpAdd<P>> for FpMul<P> {
    proof fn left_distributive(a: Fp<P>, b: Fp<P>, c: Fp<P>) {
        let (x, y, z, p) = (a.value as int, b.value as int, c.value as int, P as int);
        Fp::<P>::class_is_an_element(y + z);
        Fp::<P>::class_is_an_element(x * y);
        Fp::<P>::class_is_an_element(x * z);
        lemma_mul_mod_noop_right(x, y + z, p);
        lemma_add_mod_noop(x * y, x * z, p);
        lemma_mul_is_distributive_add(x, y, z);
    }

    proof fn right_distributive(a: Fp<P>, b: Fp<P>, c: Fp<P>) {
        let (x, y, z) = (a.value as int, b.value as int, c.value as int);
        Self::left_distributive(a, b, c);
        lemma_mul_is_commutative(x, y);
        lemma_mul_is_commutative(x, z);
        Fp::<P>::class_is_an_element(y + z);
        lemma_mul_is_commutative(x, (y + z) % (P as int));
    }
}

/// The additive monoid of `F_p`, as the machine computes it.
impl<const P: u64> ComputableMonoid for (FpAdd<P>,) {
    fn identity() -> Fp<P> {
        Fp::zero()
    }

    fn apply(lhs: Fp<P>, rhs: Fp<P>) -> Fp<P> {
        lhs.add(rhs)
    }

    fn is_identity(element: &Fp<P>) -> bool {
        element.is_zero()
    }
}

/// The multiplicative monoid of `F_p`, as the machine computes it.
impl<const P: u64> ComputableMonoid for (FpMul<P>,) {
    fn identity() -> Fp<P> {
        Fp::one()
    }

    fn apply(lhs: Fp<P>, rhs: Fp<P>) -> Fp<P> {
        lhs.product(rhs)
    }

    fn is_identity(element: &Fp<P>) -> bool {
        element.value == 1
    }
}

} // verus!
