//! Integral domains, and the GCD, unique factorization and Euclidean
//! domains between them and fields.
//!
//! # Mental model
//!
//! The integers, seen by what can be done in them. Cancel a common
//! factor (integral domain), find the largest common factor of two
//! elements (GCD domain), break an element into primes (unique
//! factorization domain), divide with a smaller remainder (Euclidean
//! domain). Each is a stronger promise than the one before it, except that
//! the Euclidean one is a different route to the GCD, not a step after
//! unique factorization:
//!
//! ```text
//! IntegralDomain -> GcdDomain -> UniqueFactorizationDomain
//! IntegralDomain -> EuclideanDomain -> GcdDomain
//! Field is a EuclideanDomain and a UniqueFactorizationDomain
//! ```
//!
//! In the integers and in the polynomials in one variable over a field,
//! division with remainder is the way in. For polynomials in
//! several variables there is no division with remainder, but there is a
//! GCD and a unique factorization, and those are what a fraction in
//! lowest terms needs.
//!
//! # Why this shape
//!
//! Each rung is a trait with the operation it promises, so a function
//! that needs a gcd asks for a [`GcdDomain`] and receives one from any
//! domain that has it. The relations that are theorems are blanket impls:
//! the Euclidean algorithm makes every Euclidean domain a GCD domain, and
//! a field is a Euclidean domain whose remainder is always zero. The ones
//! that need an algorithm for each domain are not: unique factorization
//! is declared separately by every domain that has a factoring algorithm,
//! since there is no uniform way to find one.
//!
//! The choice of which associate to call "the" gcd, and which residue to
//! call "the" remainder, is data and not a law, and each is made once, in
//! `normal_unit` and in [`ResidueSystem`]. That is what makes a gcd, a
//! fraction in lowest terms and a Hermite normal form single values and
//! not families of equal ones.
//!
//! # Examples
//!
//! The same four questions of the integers, one per rung:
//!
//! ```
//! use eqn_algebra::number::{ZAdd, ZMul};
//! use eqn_algebra::ring::domain::{
//!     EuclideanDomain, GcdDomain, IntegralDomain, UniqueFactorizationDomain,
//! };
//! use eqn_core::set::Z;
//!
//! type Integers = (ZAdd, ZMul);
//!
//! // The associate that is chosen to stand for the class of `-7`.
//! assert_eq!(Integers::normalize(Z::from(-7)), Z::from(7));
//! // A gcd, normalized, is never negative.
//! assert_eq!(Integers::gcd(Z::from(-12), Z::from(18)), Z::from(6));
//! // Division with remainder.
//! assert_eq!(
//!     Integers::div_rem(Z::from(17), &Z::from(5)),
//!     (Z::from(3), Z::from(2))
//! );
//! // Unique factorization: a unit and primes with multiplicities.
//! assert_eq!(
//!     Integers::factor(Z::from(-360)).to_string(),
//!     "-1 * 2^3 * 3^2 * 5"
//! );
//! ```
//!
//! A division with remainder need not be unique. The Euclidean division
//! of `-17` by `5` has a remainder of smaller norm, and the residue
//! system picks the nonnegative one:
//!
//! ```
//! use eqn_algebra::number::{ZAdd, ZMul};
//! use eqn_algebra::ring::domain::{EuclideanDomain, ResidueSystem};
//! use eqn_core::set::Z;
//!
//! type Integers = (ZAdd, ZMul);
//!
//! let (a, b) = (Z::from(-17), Z::from(5));
//! let (quotient, remainder) = Integers::div_rem(a.clone(), &b);
//! assert_eq!(quotient * b.clone() + remainder, a.clone());
//!
//! assert_eq!(Integers::div_residue(a, &b), (Z::from(-4), Z::from(3)));
//! ```
//!
//! A function written against the rung it needs works for every domain
//! that reaches it, a field included, with no impl written for either:
//!
//! ```
//! use eqn_algebra::field::{Fp, PrimeField};
//! use eqn_algebra::number::{ZAdd, ZMul};
//! use eqn_algebra::ring::RingElem;
//! use eqn_algebra::ring::domain::GcdDomain;
//! use eqn_core::set::Z;
//!
//! /// Whether two elements share no common factor but units.
//! fn coprime<D: GcdDomain>(a: RingElem<D>, b: RingElem<D>) -> bool {
//!     D::gcd(a, b) == D::one()
//! }
//!
//! assert!(coprime::<(ZAdd, ZMul)>(Z::from(8), Z::from(15)));
//! assert!(!coprime::<(ZAdd, ZMul)>(Z::from(6), Z::from(15)));
//! // In a field every nonzero pair is coprime.
//! assert!(coprime::<PrimeField<5>>(Fp::new(2), Fp::new(3)));
//! ```
//!
//! Natural numbers cannot be subtracted, so they are not even a ring, and
//! the rungs above a ring are refused them:
//!
//! ```compile_fail,E0277
//! use eqn_algebra::number::{NAdd, NMul};
//! use eqn_algebra::ring::domain::IntegralDomain;
//!
//! fn needs_integral_domain<D: IntegralDomain>() {}
//! needs_integral_domain::<(NAdd, NMul)>();
//! ```
//!
//! # See also
//!
//! [`crate::field::fraction`] for the field of fractions of a GCD domain,
//! and [`crate::matrix::normal_form`] for the Hermite and Smith forms,
//! which are canonical only after the residues are chosen. `eqn-poly`
//! declares unique factorization for its polynomial rings.

use std::fmt;
use std::num::NonZeroUsize;

use eqn_core::set::N;

use super::{CommutativeRing, RingElem};
use crate::field::Field;

// ================================================================================
// Integral domains
// ================================================================================

/// An integral domain: a commutative ring with `1 != 0` and no zero divisors,
/// so `a * b = 0` implies `a = 0` or `b = 0`.
///
/// Two elements are associates when each is a unit multiple of the other.
/// `normal_unit` chooses one associate in each class: `normal_unit(a)` is a
/// unit `u` such that `u * a` is the chosen associate of `a`, and associates
/// have the same chosen associate. `normal_unit(0)` is `1`.
///
/// NOTE: the choice of associates is data, not a law. It lives here because
/// a gcd and a fraction in lowest terms are unique only up to a unit, and
/// they become canonical only once a choice is made.
pub trait IntegralDomain: CommutativeRing {
    /// The unit taking `a` to its chosen associate.
    fn normal_unit(a: &RingElem<Self>) -> RingElem<Self>;

    /// The chosen associate of `a`.
    fn normalize(a: RingElem<Self>) -> RingElem<Self> {
        Self::multiply(Self::normal_unit(&a), a)
    }
}

/// A field is an integral domain whose nonzero elements are all associates
/// of `1`.
impl<F: Field> IntegralDomain for F {
    fn normal_unit(a: &RingElem<Self>) -> RingElem<Self> {
        if *a == F::zero() {
            F::one()
        } else {
            F::invert(a.clone())
        }
    }
}

// ================================================================================
// GCD domains
// ================================================================================

/// A GCD domain: an integral domain in which every two elements have a
/// greatest common divisor, a common divisor that every common divisor
/// divides.
///
/// `gcd(a, b)` is that divisor, normalized, so `gcd(0, 0) = 0`.
/// `divide_exactly(a, b)` is the unique `q` with `q * b = a`; it exists only
/// when `b` is nonzero and divides `a`, and asking otherwise is a contract
/// violation.
pub trait GcdDomain: IntegralDomain {
    /// The normalized greatest common divisor of `a` and `b`.
    fn gcd(a: RingElem<Self>, b: RingElem<Self>) -> RingElem<Self>;

    /// The quotient `a / b`, for nonzero `b` dividing `a`.
    ///
    /// # Panics
    ///
    /// May panic if `b` is zero or does not divide `a`.
    fn divide_exactly(a: RingElem<Self>, b: &RingElem<Self>) -> RingElem<Self>;

    /// The gcd of two nonzero polynomials in one variable over this domain,
    /// each given by its coefficients from the constant term up, when this
    /// domain has an algorithm for it that beats the generic one; `None`
    /// otherwise.
    ///
    /// The answer is the one the generic algorithm gives: the gcd in
    /// `R[x]`, scaled by the normal unit of its leading coefficient, as
    /// coefficients without trailing zeros.
    fn polynomial_gcd(a: &[RingElem<Self>], b: &[RingElem<Self>]) -> Option<Vec<RingElem<Self>>> {
        let _ = (a, b);
        None
    }
}

/// A unique factorization domain: a GCD domain in which every nonzero
/// nonunit is a product of irreducibles, unique up to order and associates.
///
/// `factor(a)` is that product for nonzero `a`: a unit `u` and pairwise
/// non-associate irreducibles `p_i`, each the chosen associate of its class,
/// with multiplicities `e_i` such that `a = u \prod_i p_i^{e_i}`. Factoring
/// zero is a contract violation.
pub trait UniqueFactorizationDomain: GcdDomain {
    /// The factorization of nonzero `a` into irreducibles.
    ///
    /// # Panics
    ///
    /// May panic if `a` is zero.
    fn factor(a: RingElem<Self>) -> Factorization<Self>;

    /// The factorization of `a`, or `None` if `a` is zero.
    fn checked_factor(a: RingElem<Self>) -> Option<Factorization<Self>> {
        (a != Self::zero()).then(|| Self::factor(a))
    }
}

/// A field is a unique factorization domain with no irreducibles: every
/// nonzero element is a unit.
impl<F: Field> UniqueFactorizationDomain for F {
    fn factor(a: RingElem<Self>) -> Factorization<Self> {
        assert!(a != F::zero(), "zero has no factorization");
        Factorization {
            unit: a,
            factors: Vec::new(),
        }
    }
}

/// A unit times a product of powers of irreducibles of an integral domain.
///
/// NOTE: the factors are a list, not a multiset, so two factorizations of
/// one element may list them in different orders; `PartialEq` is therefore
/// not derived.
#[derive_where::derive_where(Clone, Debug; RingElem<R>)]
pub struct Factorization<R: IntegralDomain + ?Sized> {
    /// The unit `u`.
    pub unit: RingElem<R>,
    /// The irreducibles `p_i` with their multiplicities `e_i`.
    pub factors: Vec<(RingElem<R>, NonZeroUsize)>,
}

impl<R: IntegralDomain + ?Sized> Factorization<R> {
    /// The element this factorization factors, `u \prod_i p_i^{e_i}`.
    pub fn product(self) -> RingElem<R> {
        self.factors
            .into_iter()
            .flat_map(|(factor, multiplicity)| std::iter::repeat_n(factor, multiplicity.get()))
            .fold(self.unit, R::multiply)
    }
}

/// The unit, then the factors as a product with `*`, and each multiplicity
/// above one as a power. A factor that is not a single alphanumeric token is
/// in parentheses; the unit is left out when it is one and some factor
/// follows.
impl<R: IntegralDomain + ?Sized> fmt::Display for Factorization<R>
where
    RingElem<R>: fmt::Display,
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut parts = Vec::new();
        if self.unit != R::one() || self.factors.is_empty() {
            parts.push(self.unit.to_string());
        }
        for (factor, multiplicity) in &self.factors {
            let text = factor.to_string();
            let atom = !text.is_empty() && text.chars().all(|c| c.is_ascii_alphanumeric());
            let base = match atom {
                true => text,
                false => format!("({text})"),
            };
            parts.push(match multiplicity.get() {
                1 => base,
                exponent => format!("{base}^{exponent}"),
            });
        }
        f.write_str(&parts.join(" * "))
    }
}

// ================================================================================
// Euclidean domains
// ================================================================================

/// A Euclidean domain: an integral domain with a Euclidean function `norm`
/// on its nonzero elements and a division with remainder. For `b != 0`,
/// `div_rem(a, b)` is `(q, r)` with `a = q * b + r` and either `r = 0` or
/// `norm(r) < norm(b)`.
pub trait EuclideanDomain: IntegralDomain {
    /// The Euclidean function, on nonzero elements.
    fn norm(a: &RingElem<Self>) -> N;

    /// The quotient and remainder of `a` by nonzero `b`.
    ///
    /// # Panics
    ///
    /// May panic if `b` is zero.
    fn div_rem(a: RingElem<Self>, b: &RingElem<Self>) -> (RingElem<Self>, RingElem<Self>);

    /// The remainder of `a` by nonzero `b`, the second component of
    /// [`div_rem`](Self::div_rem).
    ///
    /// # Panics
    ///
    /// May panic if `b` is zero.
    fn remainder(a: RingElem<Self>, b: &RingElem<Self>) -> RingElem<Self> {
        Self::div_rem(a, b).1
    }

    /// The quotient of `a` by nonzero `b`, the first component of
    /// [`div_rem`](Self::div_rem).
    ///
    /// # Panics
    ///
    /// May panic if `b` is zero.
    fn quotient(a: RingElem<Self>, b: &RingElem<Self>) -> RingElem<Self> {
        Self::div_rem(a, b).0
    }

    /// The normalized greatest common divisor of `a` and `b`.
    ///
    /// The default is the Euclidean algorithm. An implementor overrides it
    /// when its elements have a faster gcd than repeated division, and must
    /// then return the same normalized element.
    fn fast_gcd(a: RingElem<Self>, b: RingElem<Self>) -> RingElem<Self> {
        let (mut a, mut b) = (a, b);
        while b != Self::zero() {
            let remainder = Self::remainder(a, &b);
            a = b;
            b = Self::normalize(remainder);
        }
        Self::normalize(a)
    }

    /// The extended Euclidean algorithm: `(g, s, t)` with `g` the
    /// normalized gcd of `a` and `b` (zero when both are) and
    /// `s a + t b = g`.
    fn extended_gcd(
        a: RingElem<Self>,
        b: RingElem<Self>,
    ) -> (RingElem<Self>, RingElem<Self>, RingElem<Self>) {
        let (mut old_r, mut r) = (a, b);
        let (mut old_s, mut s) = (Self::one(), Self::zero());
        let (mut old_t, mut t) = (Self::zero(), Self::one());
        while r != Self::zero() {
            let (quotient, remainder) = Self::div_rem(old_r, &r);
            let next_s = Self::add(
                old_s,
                Self::negate(Self::multiply(quotient.clone(), s.clone())),
            );
            let next_t = Self::add(old_t, Self::negate(Self::multiply(quotient, t.clone())));
            (old_r, r) = (r, remainder);
            (old_s, s) = (s, next_s);
            (old_t, t) = (t, next_t);
        }
        let unit = Self::normal_unit(&old_r);
        (
            Self::multiply(unit.clone(), old_r),
            Self::multiply(unit.clone(), old_s),
            Self::multiply(unit, old_t),
        )
    }

    /// The gcd of two nonzero polynomials in one variable over this domain,
    /// as in [`GcdDomain::polynomial_gcd`]. A Euclidean domain forwards its
    /// GCD domain's answer from here, since the blanket impl of
    /// [`GcdDomain`] leaves it no other place to say it.
    fn fast_polynomial_gcd(
        a: &[RingElem<Self>],
        b: &[RingElem<Self>],
    ) -> Option<Vec<RingElem<Self>>> {
        let _ = (a, b);
        None
    }
}

/// A Euclidean domain is a GCD domain: the Euclidean algorithm terminates
/// because the norm of the remainder decreases, and its last nonzero
/// remainder is a gcd.
impl<E: EuclideanDomain> GcdDomain for E {
    fn gcd(a: RingElem<Self>, b: RingElem<Self>) -> RingElem<Self> {
        E::fast_gcd(a, b)
    }

    fn divide_exactly(a: RingElem<Self>, b: &RingElem<Self>) -> RingElem<Self> {
        E::quotient(a, b)
    }

    fn polynomial_gcd(a: &[RingElem<Self>], b: &[RingElem<Self>]) -> Option<Vec<RingElem<Self>>> {
        E::fast_polynomial_gcd(a, b)
    }
}

/// A field is a Euclidean domain whose division leaves no remainder.
impl<F: Field> EuclideanDomain for F {
    fn norm(_: &RingElem<Self>) -> N {
        N::ZERO
    }

    fn div_rem(a: RingElem<Self>, b: &RingElem<Self>) -> (RingElem<Self>, RingElem<Self>) {
        (F::multiply(a, F::invert(b.clone())), F::zero())
    }
}

/// A Euclidean domain with a chosen residue in each class modulo a nonzero
/// element. For `b != 0`, `div_residue(a, b)` is a division with remainder
/// `(q, r)`, so `a = q * b + r` and either `r = 0` or `norm(r) < norm(b)`,
/// and `r` depends only on the class of `a` in `R / (b)`: it is the same
/// for `a + c * b`, and the same modulo any associate of `b`.
///
/// NOTE: like the choice of associates, the choice of residues is data, not
/// a law. A matrix has many echelon forms over a Euclidean domain, and one
/// of them becomes canonical only once both choices are made.
pub trait ResidueSystem: EuclideanDomain {
    /// The quotient of `a` by nonzero `b`, and the chosen residue of `a`
    /// modulo `b`.
    ///
    /// # Panics
    ///
    /// May panic if `b` is zero.
    fn div_residue(a: RingElem<Self>, b: &RingElem<Self>) -> (RingElem<Self>, RingElem<Self>);
}

/// Modulo a nonzero element of a field there is one class, and its chosen
/// residue is zero.
impl<F: Field> ResidueSystem for F {
    fn div_residue(a: RingElem<Self>, b: &RingElem<Self>) -> (RingElem<Self>, RingElem<Self>) {
        F::div_rem(a, b)
    }
}

#[cfg(test)]
mod tests {
    use eqn_core::set::Z;

    use super::*;
    use crate::field::{Fp, PrimeField};
    use crate::number::{ZAdd, ZMul};
    use crate::ring::SemiRing;

    type Integers = (ZAdd, ZMul);
    type F5 = PrimeField<5>;

    fn integers() -> Vec<Z> {
        (-12..=12)
            .map(Z::from)
            .chain([Z::from(2).pow(70) * Z::from(3), -Z::from(3).pow(50)])
            .collect()
    }

    fn residues() -> Vec<Fp<5>> {
        (0..5).map(Fp::new).collect()
    }

    /// Checks that `R` has no zero divisors and that `normal_unit` picks one
    /// associate per class: it returns a unit, and `a` and `-a` normalize to
    /// the same element.
    fn assert_integral_domain_laws<R: GcdDomain>(elements: &[RingElem<R>]) {
        assert_ne!(R::one(), R::zero());
        for a in elements {
            let unit = R::normal_unit(a);
            assert_eq!(
                R::multiply(R::divide_exactly(R::one(), &unit), unit),
                R::one()
            );
            assert_eq!(R::normalize(a.clone()), R::normalize(R::negate(a.clone())));
            assert_eq!(
                R::normalize(R::normalize(a.clone())),
                R::normalize(a.clone())
            );

            for b in elements {
                if *a != R::zero() && *b != R::zero() {
                    assert_ne!(R::multiply(a.clone(), b.clone()), R::zero());
                }
            }
        }
    }

    /// Checks `a = q b + r` with `r = 0` or `norm(r) < norm(b)` for every
    /// nonzero divisor.
    fn assert_division_with_remainder<E: EuclideanDomain>(elements: &[RingElem<E>]) {
        for a in elements {
            for b in elements.iter().filter(|b| **b != E::zero()) {
                let (quotient, remainder) = E::div_rem(a.clone(), b);
                assert_eq!(
                    E::add(E::multiply(quotient, b.clone()), remainder.clone()),
                    *a
                );
                assert!(remainder == E::zero() || E::norm(&remainder) < E::norm(b));
            }
        }
    }

    /// Checks that `div_residue` divides with remainder and that its
    /// residue is the same for every element of a class modulo `b`, and
    /// modulo the chosen associate of `b`.
    fn assert_one_residue_per_class<E: ResidueSystem>(elements: &[RingElem<E>]) {
        for a in elements {
            for b in elements.iter().filter(|b| **b != E::zero()) {
                let (quotient, residue) = E::div_residue(a.clone(), b);
                assert_eq!(
                    E::add(E::multiply(quotient, b.clone()), residue.clone()),
                    *a
                );
                assert!(residue == E::zero() || E::norm(&residue) < E::norm(b));
                assert_eq!(
                    E::div_residue(a.clone(), &E::normalize(b.clone())).1,
                    residue
                );
                for c in elements {
                    let shifted = E::add(a.clone(), E::multiply(c.clone(), b.clone()));
                    assert_eq!(E::div_residue(shifted, b).1, residue);
                }
            }
        }
    }

    /// Checks that `gcd(a, b)` is normalized, divides `a` and `b`, and is
    /// divided by every common divisor drawn from `elements`.
    fn assert_gcd_is_greatest<E: EuclideanDomain>(elements: &[RingElem<E>]) {
        for a in elements {
            for b in elements {
                let gcd = E::gcd(a.clone(), b.clone());
                assert_eq!(E::normalize(gcd.clone()), gcd);
                assert!(divides::<E>(&gcd, a) && divides::<E>(&gcd, b));
                for c in elements {
                    if divides::<E>(c, a) && divides::<E>(c, b) {
                        assert!(divides::<E>(c, &gcd));
                    }
                }
            }
        }
    }

    /// `d | a`, decided by the remainder of `a` on division by `d`.
    fn divides<E: EuclideanDomain>(d: &RingElem<E>, a: &RingElem<E>) -> bool {
        if *d == E::zero() {
            *a == E::zero()
        } else {
            E::div_rem(a.clone(), d).1 == E::zero()
        }
    }

    #[test]
    fn a_factorization_prints_its_unit_and_factors_as_a_product() {
        let one = NonZeroUsize::new(1).unwrap();
        let two = NonZeroUsize::new(2).unwrap();
        let unit = Factorization::<Integers> {
            unit: Z::from(-1),
            factors: vec![(Z::from(2), one), (Z::from(3), two), (Z::from(-5), one)],
        };
        assert_eq!(unit.to_string(), "-1 * 2 * 3^2 * (-5)");
        let monic = Factorization::<Integers> {
            unit: Z::from(1),
            factors: vec![(Z::from(2), one), (Z::from(3), one)],
        };
        assert_eq!(monic.to_string(), "2 * 3");
        let trivial = Factorization::<Integers> {
            unit: Z::from(1),
            factors: Vec::new(),
        };
        assert_eq!(trivial.to_string(), "1");
    }

    #[test]
    fn integers_are_an_integral_domain_normalized_to_nonnegatives() {
        assert_integral_domain_laws::<Integers>(&integers());
        assert_eq!(Integers::normalize(Z::from(-6)), Z::from(6));
        assert_eq!(Integers::normalize(Z::ZERO), Z::ZERO);
    }

    #[test]
    fn integer_division_leaves_a_remainder_smaller_than_the_divisor() {
        assert_division_with_remainder::<Integers>(&integers());
    }

    #[test]
    fn integer_residues_are_the_nonnegative_remainders() {
        let small: Vec<_> = (-12..=12).map(Z::from).collect();
        assert_one_residue_per_class::<Integers>(&small);
        for (a, b, residue) in [(7, 5, 2), (-7, 5, 3), (7, -5, 2), (-7, -5, 3), (-10, 5, 0)] {
            assert_eq!(
                Integers::div_residue(Z::from(a), &Z::from(b)).1,
                Z::from(residue)
            );
        }
    }

    #[test]
    fn integer_gcd_is_the_greatest_common_divisor() {
        let small: Vec<_> = (-12..=12).map(Z::from).collect();
        assert_gcd_is_greatest::<Integers>(&small);
        assert_eq!(Integers::gcd(Z::from(-12), Z::from(18)), Z::from(6));
        assert_eq!(Integers::gcd(Z::ZERO, Z::ZERO), Z::ZERO);
        assert_eq!(
            Integers::gcd(
                Z::from(2).pow(70) * Z::from(3),
                Z::from(2).pow(65) * Z::from(5)
            ),
            Z::from(2).pow(65)
        );
    }

    #[test]
    fn integer_exact_division_undoes_multiplication() {
        for a in integers() {
            for b in integers().into_iter().filter(|b| *b != Z::ZERO) {
                let product = Integers::multiply(a.clone(), b.clone());
                assert_eq!(Integers::divide_exactly(product, &b), a);
            }
        }
    }

    #[test]
    fn a_prime_field_is_a_euclidean_domain_with_zero_remainders() {
        assert_integral_domain_laws::<F5>(&residues());
        assert_division_with_remainder::<F5>(&residues());
        assert_gcd_is_greatest::<F5>(&residues());
        assert_one_residue_per_class::<F5>(&residues());
        for a in residues() {
            assert_eq!(F5::div_rem(a, &Fp::new(3)).1, Fp::zero());
        }
        assert_eq!(F5::gcd(Fp::new(3), Fp::new(4)), Fp::one());
        assert_eq!(F5::gcd(Fp::zero(), Fp::zero()), Fp::zero());
    }

    /// The primes of `factor(a)` with their multiplicities, after checking
    /// that they multiply back to `a`.
    fn integer_factors(a: Z) -> Vec<(Z, usize)> {
        let factorization = Integers::factor(a.clone());
        let factors = factorization
            .factors
            .iter()
            .map(|(p, e)| (p.clone(), e.get()))
            .collect();
        assert_eq!(factorization.product(), a);
        factors
    }

    #[test]
    fn integers_factor_into_a_sign_and_ascending_prime_powers() {
        let z = |n: i64| Z::from(n);
        assert_eq!(
            integer_factors(z(-360)),
            vec![(z(2), 3), (z(3), 2), (z(5), 1)]
        );
        assert_eq!(Integers::factor(z(-360)).unit, z(-1));
        assert_eq!(integer_factors(z(1)), vec![]);
        assert_eq!(integer_factors(z(-1)), vec![]);
        assert_eq!(integer_factors(z(97)), vec![(z(97), 1)]);
        assert_eq!(integer_factors(z(7).pow(20)), vec![(z(7), 20)]);
    }

    #[test]
    fn integers_beyond_trial_division_split_into_their_primes() {
        let z = |n: i64| Z::from(n);
        let mersenne = z(2).pow(61) - z(1);
        assert_eq!(integer_factors(mersenne.clone()), vec![(mersenne, 1)]);
        assert_eq!(
            integer_factors(z(1_000_003) * z(1_000_033)),
            vec![(z(1_000_003), 1), (z(1_000_033), 1)]
        );
        assert_eq!(
            integer_factors(z(2).pow(70) * z(4_294_967_291).pow(2) * z(1_000_003)),
            vec![(z(2), 70), (z(1_000_003), 1), (z(4_294_967_291), 2)]
        );
        // 2^{64} + 1 = 274177 * 67280421310721
        assert_eq!(
            integer_factors(z(2).pow(64) + z(1)),
            vec![(z(274_177), 1), (z(67_280_421_310_721), 1)]
        );
    }

    #[test]
    fn a_field_factors_every_nonzero_element_as_a_unit() {
        for a in residues().into_iter().filter(|a| *a != Fp::zero()) {
            let factorization = F5::factor(a);
            assert!(factorization.factors.is_empty());
            assert_eq!(factorization.unit, a);
        }
    }

    #[test]
    fn zero_has_no_checked_factorization_in_the_integers_or_a_field() {
        assert!(Integers::checked_factor(Z::from(0)).is_none());
        assert!(Integers::checked_factor(Z::from(12)).is_some());
        assert!(F5::checked_factor(Fp::new(0)).is_none());
        assert!(F5::checked_factor(Fp::new(3)).is_some());
    }
}
