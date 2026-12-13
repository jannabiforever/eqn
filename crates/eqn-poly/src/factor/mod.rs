//! Factorization in `F[x]`: a square-free decomposition over any perfect
//! field, then a splitting of each square-free part that depends on `F`.

use std::num::NonZeroUsize;

use eqn_algebra::field::Field;
use eqn_algebra::ring::domain::{
    Factorization, GcdDomain, IntegralDomain, UniqueFactorizationDomain,
};
use eqn_algebra::ring::{RingElem, SemiRing};

use crate::univariate::{Univariate, UnivariateRing};

pub mod finite;
pub mod multivariate;
pub mod rational;

/// A perfect field: of characteristic zero, or of prime characteristic `p`
/// with the Frobenius map `a \mapsto a^p` onto.
pub trait PerfectField: Field {
    /// The characteristic, zero or a prime.
    const CHARACTERISTIC: u64;

    /// The unique `b` with `b^p = a`, in prime characteristic `p`. Asking in
    /// characteristic zero is a contract violation.
    fn frobenius_preimage(a: RingElem<Self>) -> RingElem<Self>;
}

/// A perfect field with a splitting algorithm: one that splits every monic
/// square-free polynomial over it into monic irreducibles.
pub trait FactorableField: PerfectField + Sized {
    /// The monic irreducible factors of a monic square-free polynomial of
    /// positive degree.
    fn split_square_free(f: Univariate<Self>) -> Vec<Univariate<Self>>;
}

/// `F[x]` over a field with a splitting algorithm factors into its leading
/// coefficient and powers of monic irreducibles.
impl<F: FactorableField> UniqueFactorizationDomain for UnivariateRing<F> {
    fn factor(a: Univariate<F>) -> Factorization<Self> {
        assert!(!a.is_zero(), "zero has no factorization");
        let unit = Univariate::constant(a.leading().expect("nonzero").clone());
        let factors = Self::multiply(Self::normal_unit(&a), a)
            .square_free_decomposition()
            .into_iter()
            .flat_map(|(part, multiplicity)| {
                F::split_square_free(part)
                    .into_iter()
                    .map(move |irreducible| (irreducible, multiplicity))
            })
            .collect();
        Factorization { unit, factors }
    }
}

impl<F: PerfectField> Univariate<F> {
    /// The square-free decomposition of a monic polynomial: pairwise coprime
    /// monic square-free `a_i` of positive degree with distinct `e_i` such
    /// that `self = \prod_i a_i^{e_i}`.
    ///
    /// See Yun's algorithm, extended to prime characteristic by taking
    /// `p`-th roots of the part whose derivative vanishes.
    pub fn square_free_decomposition(self) -> Vec<(Self, NonZeroUsize)> {
        self.square_free_parts(NonZeroUsize::MIN)
    }

    /// `square_free_decomposition` with every multiplicity scaled by `scale`.
    fn square_free_parts(self, scale: NonZeroUsize) -> Vec<(Self, NonZeroUsize)> {
        if self.degree().unwrap_or(0) == 0 {
            return Vec::new();
        }
        let derivative = self.clone().derive();
        if derivative.is_zero() {
            return self
                .frobenius_preimage()
                .square_free_parts(Self::times_p(scale));
        }

        let mut parts = Vec::new();
        let mut rest = UnivariateRing::gcd(self.clone(), derivative);
        let mut square_free = UnivariateRing::divide_exactly(self, &rest);
        for multiplicity in (1..).filter_map(NonZeroUsize::new) {
            if square_free.degree() == Some(0) {
                break;
            }
            let persisting = UnivariateRing::gcd(square_free.clone(), rest.clone());
            let ending = UnivariateRing::divide_exactly(square_free, &persisting);
            if ending.degree() != Some(0) {
                let scaled = scale
                    .checked_mul(multiplicity)
                    .expect("multiplicity overflow");
                parts.push((ending, scaled));
            }
            rest = UnivariateRing::divide_exactly(rest, &persisting);
            square_free = persisting;
        }

        if rest.degree() != Some(0) {
            parts.extend(
                rest.frobenius_preimage()
                    .square_free_parts(Self::times_p(scale)),
            );
        }
        parts
    }

    /// The `g` with `g(x)^p = self`, for `self` a polynomial in `x^p`.
    fn frobenius_preimage(self) -> Self {
        let p = Self::characteristic();
        Self::new(
            self.into_coefficients()
                .into_iter()
                .step_by(p)
                .map(F::frobenius_preimage)
                .collect(),
        )
    }

    fn times_p(scale: NonZeroUsize) -> NonZeroUsize {
        scale
            .checked_mul(NonZeroUsize::new(Self::characteristic()).expect("positive"))
            .expect("multiplicity overflow")
    }

    /// The characteristic, which is positive wherever it is asked: a
    /// derivative vanishes on a polynomial of positive degree only there.
    fn characteristic() -> usize {
        assert!(
            F::CHARACTERISTIC > 0,
            "a derivative vanished in characteristic zero"
        );
        usize::try_from(F::CHARACTERISTIC).expect("characteristic fits in usize")
    }
}
