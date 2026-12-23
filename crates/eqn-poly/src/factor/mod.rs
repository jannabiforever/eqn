//! Factorization in `F[x]`: a square-free decomposition over any perfect
//! field, then a splitting of each square-free part that depends on `F`.
//!
//! # Mental model
//!
//! Factoring is two problems of different character. Separating repeated
//! factors is the same for every field: a repeated factor of `f` divides
//! `f` and `f'`, so a gcd finds it. Splitting a square-free polynomial
//! into irreducibles is where the field matters. Over a finite field with
//! `q` elements the irreducibles whose degree divides `d` are the factors
//! of `x^{q^d} - x`, so distinct-degree splitting then equal-degree
//! splitting finds them; over
//! the rationals the polynomial is reduced modulo a prime, factored
//! there, and the factors are lifted back and recombined.
//!
//! # Why this shape
//!
//! The first problem is a trait about the field, [`PerfectField`], and the
//! second is one more, [`FactorableField`]. A field becomes factorable by
//! implementing only the splitting; the square-free decomposition, the
//! multiplicities and the [`Factorization`] it returns come with it. And
//! because [`UniqueFactorizationDomain`] is implemented where a splitting
//! is declared, asking to factor over a ring with no known algorithm is a
//! compile error and not a run-time surprise.
//!
//! Perfectness is the hypothesis square-free decomposition needs. In
//! characteristic `p` a polynomial can have a zero derivative without being
//! constant (`x^p`), and the decomposition continues by taking `p`-th
//! roots, which exist exactly when the Frobenius map is onto.
//!
//! # Examples
//!
//! Multiplicities are part of the answer. Over the rationals
//! `(x^2 - 1)^2 (x^2 + 1)` has three irreducible factors, and the
//! factorization multiplies back to the polynomial:
//!
//! ```
//! use eqn_algebra::number::{QAdd, QMul};
//! use eqn_algebra::ring::domain::UniqueFactorizationDomain;
//! use eqn_poly::Polynomial;
//! use eqn_poly::univariate::{Univariate, UnivariateRing};
//!
//! let f = "(x^2 - 1)^2 (x^2 + 1)"
//!     .parse::<Polynomial<(QAdd, QMul)>>()
//!     .unwrap();
//! let f = Univariate::try_from(f).unwrap();
//!
//! let factorization = UnivariateRing::factor(f.clone());
//! assert_eq!(factorization.factors.len(), 3);
//! assert_eq!(factorization.product(), f);
//! ```
//!
//! In characteristic two `x^2 + 1` has a zero derivative, and is
//! `(x + 1)^2`:
//!
//! ```
//! use eqn_algebra::field::PrimeField;
//! use eqn_algebra::ring::domain::UniqueFactorizationDomain;
//! use eqn_poly::Polynomial;
//! use eqn_poly::univariate::{Univariate, UnivariateRing};
//!
//! let f = "x^2 + 1".parse::<Polynomial<PrimeField<2>>>().unwrap();
//! let factorization = UnivariateRing::factor(Univariate::try_from(f).unwrap());
//!
//! assert_eq!(factorization.factors.len(), 1);
//! assert_eq!(factorization.factors[0].1.get(), 2);
//! ```
//!
//! Polynomials in several symbols factor by the same trait, over the
//! integers as well:
//!
//! ```
//! use eqn_algebra::number::{ZAdd, ZMul};
//! use eqn_algebra::ring::domain::UniqueFactorizationDomain;
//! use eqn_poly::{Polynomial, PolynomialRing};
//!
//! let f = "x^2 - y^2".parse::<Polynomial<(ZAdd, ZMul)>>().unwrap();
//!
//! assert_eq!(PolynomialRing::factor(f).factors.len(), 2);
//! ```
//!
//! Where no splitting is declared there is no factoring. The integers are
//! not a field, so the univariate ring over them does not factor (the
//! polynomial ring over them does, as above):
//!
//! ```compile_fail,E0277
//! use eqn_algebra::number::{ZAdd, ZMul};
//! use eqn_algebra::ring::domain::UniqueFactorizationDomain;
//! use eqn_poly::univariate::UnivariateRing;
//!
//! fn needs_ufd<R: UniqueFactorizationDomain>() {}
//! needs_ufd::<UnivariateRing<(ZAdd, ZMul)>>();
//! ```
//!
//! # See also
//!
//! - [`finite`]: the splitting over finite fields, and [`finite::GaloisField`].
//! - [`crate::univariate::UnivariateRing`]: the ring whose elements are
//!   factored.
//! - [`crate::solver::PolynomialSolver`]: roots found by factoring.
//! - [`crate::integration`], [`crate::rational_solutions`],
//!   [`crate::polynomial_solutions`], [`crate::real_algebraic`]: callers that
//!   need factors of denominators, indicial polynomials and minimal
//!   polynomials.

use std::num::NonZeroUsize;

use eqn_algebra::field::Field;
use eqn_algebra::ring::domain::{
    Factorization, GcdDomain, IntegralDomain, UniqueFactorizationDomain,
};
use eqn_algebra::ring::{RingElem, SemiRing};

use crate::univariate::{Univariate, UnivariateRing};

pub mod finite;
mod multivariate;
mod rational;

/// A perfect field: of characteristic zero, or of prime characteristic `p`
/// with the Frobenius map `a \mapsto a^p` onto.
pub trait PerfectField: Field {
    /// The characteristic, zero or a prime.
    const CHARACTERISTIC: u64;

    /// The unique `b` with `b^p = a`, in prime characteristic `p`. Asking in
    /// characteristic zero is a contract violation.
    fn frobenius_preimage(a: RingElem<Self>) -> RingElem<Self>;

    /// The monic gcd of two polynomials over this field, zero for two
    /// zeros. A field overrides it when it has a faster algorithm than the
    /// Euclidean one, and must then return the same polynomial.
    fn univariate_gcd(a: Univariate<Self>, b: Univariate<Self>) -> Univariate<Self>
    where
        Self: Sized,
    {
        UnivariateRing::gcd(a, b)
    }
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
        let mut rest = F::univariate_gcd(self.clone(), derivative);
        let mut square_free = UnivariateRing::divide_exactly(self, &rest);
        for multiplicity in (1..).filter_map(NonZeroUsize::new) {
            if square_free.degree() == Some(0) {
                break;
            }
            let persisting = F::univariate_gcd(square_free.clone(), rest.clone());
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
