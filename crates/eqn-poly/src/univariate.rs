//! Polynomials in one indeterminate, `R[x]`.
//!
//! Unlike the free algebra [`Polynomial<R>`] on any number of symbols, `F[x]`
//! over a field is a Euclidean domain: it has division with remainder and a
//! gcd.
//!
//! # Mental model
//!
//! An element of `R[x]` is its list of coefficients, from the constant term
//! to the leading one. Dividing `a` by `b` in `F[x]` is long division:
//! cancel the leading term of `a` with a multiple of `b`, and repeat until
//! the degree falls below that of `b`. The degree is the Euclidean norm, so
//! the remainders shrink and Euclid's algorithm ends.
//!
//! # Why this shape
//!
//! Long division cancels a leading coefficient by multiplying with its
//! inverse, so it exists where every nonzero coefficient is invertible and
//! nowhere else. The methods that divide are therefore defined for `F[x]`
//! over a field alone, and [`UnivariateRing<F>`] is a
//! [`EuclideanDomain`] for exactly those `F`. Over `Z` the polynomial ring
//! still has gcds, by way of [`crate::PolynomialRing`], but it does not
//! pretend to divide.
//!
//! A polynomial in one symbol is a separate type from the multivariate
//! [`Polynomial`] so that its degree and leading coefficient are always
//! defined and cheap, which gcd, factoring and root finding all rely on.
//! The two convert into each other, and
//! [`Polynomial::in_symbol`](crate::Polynomial::in_symbol) reads a
//! multivariate polynomial as a univariate one over a polynomial ring.
//!
//! # Examples
//!
//! Division with remainder and the Bezout identity over `F_7`:
//!
//! ```
//! use eqn_algebra::field::PrimeField;
//! use eqn_poly::Polynomial;
//! use eqn_poly::univariate::Univariate;
//!
//! type F7 = PrimeField<7>;
//! let p = |s: &str| Univariate::try_from(s.parse::<Polynomial<F7>>().unwrap()).unwrap();
//!
//! let (quotient, remainder) = p("x^3 + 2").div_rem(&p("x + 1"));
//! assert_eq!(quotient, p("x^2 - x + 1"));
//! assert_eq!(remainder, p("1"));
//!
//! let (a, b) = (p("x^2 - 1"), p("x^2 + 2 x + 1"));
//! let (gcd, s, t) = a.clone().extended_gcd(b.clone());
//! assert_eq!(gcd, p("x + 1"));
//! assert_eq!(&s * &a + &t * &b, gcd);
//! ```
//!
//! Over the integers the same call is refused, since dividing by `2 x`
//! would need `1/2`:
//!
//! ```compile_fail,E0599
//! use eqn_algebra::number::{ZAdd, ZMul};
//! use eqn_poly::univariate::Univariate;
//!
//! let a = Univariate::<(ZAdd, ZMul)>::x();
//! let _ = a.clone().div_rem(&a);
//! ```
//!
//! # See also
//!
//! - [`crate::factor`]: factoring a polynomial of this type, and where it is
//!   available.
//! - [`crate::finite_field`]: `F_p[x]` modulo an irreducible polynomial.
//! - [`crate::ore`]: the same coefficients with a noncommuting variable.

use std::collections::{BTreeMap, BTreeSet};
use std::marker::PhantomData;
use std::num::NonZeroUsize;
use std::ops::{Add, Mul, Neg, Rem, Sub};

use eqn_algebra::differential::{Additive, Commuting, Derivation, DifferentialRing, Leibniz};
use eqn_algebra::field::Field;
use eqn_algebra::ring::domain::{EuclideanDomain, IntegralDomain, ResidueSystem};
use eqn_algebra::ring::{CommutativeRing, RingElem, SemiRing};
use eqn_core::op::BinaryOperator;
use eqn_core::set::{N, Set};
use eqn_core::symbol::Symbol;

use crate::{Monomial, Polynomial};

/// An element of `R[x]` over a commutative ring `R`: its coefficients from
/// the constant term to the leading one, which is never zero, so equality is
/// equality of polynomials.
#[derive_where::derive_where(Clone, Debug, Eq, Hash, PartialEq; RingElem<R>)]
#[derive_where(Default)]
pub struct Univariate<R: CommutativeRing>(Vec<RingElem<R>>);

impl<R: CommutativeRing> Univariate<R> {
    /// The polynomial with these coefficients, from the constant term up.
    pub fn new(coefficients: Vec<RingElem<R>>) -> Self {
        let mut polynomial = Self(coefficients);
        polynomial.trim();
        polynomial
    }

    /// The zero polynomial.
    pub fn zero() -> Self {
        Self(Vec::new())
    }

    /// The constant polynomial `1`.
    pub fn one() -> Self {
        Self(vec![R::one()])
    }

    /// The indeterminate `x`.
    pub fn x() -> Self {
        Self(vec![R::zero(), R::one()])
    }

    /// The constant polynomial `value`.
    pub fn constant(value: RingElem<R>) -> Self {
        Self::new(vec![value])
    }

    /// The coefficients, from the constant term to the leading one.
    pub fn coefficients(&self) -> &[RingElem<R>] {
        &self.0
    }

    /// The coefficients by value, from the constant term to the leading one.
    pub fn into_coefficients(self) -> Vec<RingElem<R>> {
        self.0
    }

    /// Whether this is the zero polynomial.
    pub fn is_zero(&self) -> bool {
        self.0.is_empty()
    }

    /// The degree, or `None` for the zero polynomial.
    pub fn degree(&self) -> Option<usize> {
        self.0.len().checked_sub(1)
    }

    /// The leading coefficient, or `None` for the zero polynomial.
    pub fn leading(&self) -> Option<&RingElem<R>> {
        self.0.last()
    }

    /// The image under the ring map `R[x] \to R` that sends `x` to `point`.
    pub fn eval(&self, point: RingElem<R>) -> RingElem<R> {
        self.0.iter().rev().fold(R::zero(), |value, coefficient| {
            R::add(R::multiply(value, point.clone()), coefficient.clone())
        })
    }

    /// The formal derivative, `\sum_i i c_i x^{i - 1}` of `\sum_i c_i x^i`.
    pub fn derive(self) -> Self {
        Self::new(
            self.0
                .into_iter()
                .enumerate()
                .skip(1)
                .map(|(i, coefficient)| R::multiply(R::from_usize(i), coefficient))
                .collect(),
        )
    }

    /// The image under the coefficientwise map `f: R \to S`, a ring map
    /// `R[x] \to S[x]` when `f` is a ring map.
    pub fn map_coefficients<S: CommutativeRing>(
        self,
        f: impl FnMut(RingElem<R>) -> RingElem<S>,
    ) -> Univariate<S> {
        Univariate::new(self.0.into_iter().map(f).collect())
    }

    fn trim(&mut self) {
        let zero = R::zero();
        while self.0.last() == Some(&zero) {
            self.0.pop();
        }
    }
}

impl<F: Field> Univariate<F> {
    /// The monic associate, or zero for the zero polynomial.
    pub fn monic(self) -> Self {
        match self.leading() {
            Some(leading) => {
                let inverse = F::invert(leading.clone());
                self.map_coefficients(|coefficient| F::multiply(inverse.clone(), coefficient))
            }
            None => self,
        }
    }

    /// `self^exponent` reduced modulo `modulus`.
    ///
    /// # Panics
    ///
    /// Panics if `modulus` is zero.
    pub fn pow_mod(self, exponent: &N, modulus: &Self) -> Self {
        let base = self % modulus;
        (0..exponent.bits())
            .rev()
            .fold(Self::one() % modulus, |result, bit| {
                let squared = &result * &result % modulus;
                if exponent.bit(bit) {
                    &squared * &base % modulus
                } else {
                    squared
                }
            })
    }

    /// Division with remainder: `(q, r)` with `self = q * divisor + r` and
    /// `deg r < deg divisor`.
    ///
    /// # Panics
    ///
    /// Panics if `divisor` is zero.
    pub fn div_rem(mut self, divisor: &Self) -> (Self, Self) {
        let leading = divisor.leading().expect("division by the zero polynomial");
        if self.0.len() < divisor.0.len() {
            return (Self::zero(), self);
        }

        let leading_inverse = F::invert(leading.clone());
        let mut quotient = vec![F::zero(); self.0.len() - divisor.0.len() + 1];
        while self.0.len() >= divisor.0.len() {
            let shift = self.0.len() - divisor.0.len();
            let coefficient =
                F::multiply(self.0[self.0.len() - 1].clone(), leading_inverse.clone());
            for (i, divisor_coefficient) in divisor.0.iter().enumerate() {
                let product = F::multiply(coefficient.clone(), divisor_coefficient.clone());
                self.0[i + shift] = F::add(self.0[i + shift].clone(), F::negate(product));
            }
            quotient[shift] = coefficient;
            self.trim();
        }
        (Self::new(quotient), self)
    }

    /// The extended Euclidean algorithm: `(g, s, t)` with `g` the monic gcd
    /// of `self` and `other` (zero when both are) and `s self + t other = g`.
    pub fn extended_gcd(self, other: Self) -> (Self, Self, Self) {
        let (mut old_r, mut r) = (self, other);
        let (mut old_s, mut s) = (Self::one(), Self::zero());
        let (mut old_t, mut t) = (Self::zero(), Self::one());
        while !r.is_zero() {
            let (quotient, remainder) = old_r.div_rem(&r);
            let next_s = old_s - &quotient * &s;
            let next_t = old_t - &quotient * &t;
            (old_r, r) = (r, remainder);
            (old_s, s) = (s, next_s);
            (old_t, t) = (t, next_t);
        }
        let Some(leading) = old_r.leading().cloned() else {
            return (old_r, old_s, old_t);
        };
        let unit = Self::constant(F::invert(leading));
        (&unit * &old_r, &unit * &old_s, &unit * &old_t)
    }
}

impl<R: CommutativeRing> Add for Univariate<R> {
    type Output = Self;

    fn add(mut self, rhs: Self) -> Self {
        self.0.resize(self.0.len().max(rhs.0.len()), R::zero());
        for (target, coefficient) in self.0.iter_mut().zip(rhs.0) {
            *target = R::add(target.clone(), coefficient);
        }
        Self::new(self.0)
    }
}

impl<R: CommutativeRing> Sub for Univariate<R> {
    type Output = Self;

    fn sub(self, rhs: Self) -> Self {
        self + -rhs
    }
}

impl<R: CommutativeRing> Neg for Univariate<R> {
    type Output = Self;

    fn neg(self) -> Self {
        Self(self.0.into_iter().map(R::negate).collect())
    }
}

impl<R: CommutativeRing> Mul for &Univariate<R> {
    type Output = Univariate<R>;

    fn mul(self, rhs: Self) -> Univariate<R> {
        if self.is_zero() || rhs.is_zero() {
            return Univariate::zero();
        }
        let mut product = vec![R::zero(); self.0.len() + rhs.0.len() - 1];
        for (i, a) in self.0.iter().enumerate() {
            for (j, b) in rhs.0.iter().enumerate() {
                product[i + j] = R::add(product[i + j].clone(), R::multiply(a.clone(), b.clone()));
            }
        }
        Univariate::new(product)
    }
}

impl<R: CommutativeRing> Mul for Univariate<R> {
    type Output = Self;

    fn mul(self, rhs: Self) -> Self {
        &self * &rhs
    }
}

/// The remainder of division with remainder.
///
/// # Panics
///
/// Panics if `modulus` is zero.
impl<F: Field> Rem<&Univariate<F>> for Univariate<F> {
    type Output = Self;

    fn rem(self, modulus: &Self) -> Self {
        self.div_rem(modulus).1
    }
}

impl<R: CommutativeRing> Set for Univariate<R> {}

#[derive(BinaryOperator)]
#[operator(
    domain = Univariate<R>,
    symbol = R::ADD_SYMBOL,
    apply = Add::add,
    identity = Univariate::zero(),
    inverse = Neg::neg,
    inverse_symbol = R::SUB_SYMBOL,
    associative,
    commutative,
)]
/// Addition in `R[x]`.
pub struct UnivariateAdd<R: CommutativeRing>(PhantomData<R>);

#[derive(BinaryOperator)]
#[operator(
    domain = Univariate<R>,
    symbol = R::MUL_SYMBOL,
    apply = Mul::mul,
    identity = Univariate::one(),
    associative,
    commutative,
)]
/// Multiplication in `R[x]`.
pub struct UnivariateMul<R: CommutativeRing>(PhantomData<R>);

/// The commutative ring `R[x]` over a commutative ring `R`.
///
/// A newtype rather than the `(UnivariateAdd, UnivariateMul)` tuple so this
/// crate can implement foreign traits on it.
pub struct UnivariateRing<R: CommutativeRing>(PhantomData<R>);

impl<R: CommutativeRing> SemiRing for UnivariateRing<R> {
    type Domain = Univariate<R>;
    type Addition = UnivariateAdd<R>;
    type Multiplication = UnivariateMul<R>;
}

/// The derivation `d/dx` of `R[x]`, a family of one member.
pub struct UnivariateDerivative<R: CommutativeRing>(PhantomData<R>);

impl<R: CommutativeRing> Derivation for UnivariateDerivative<R> {
    type Domain = Univariate<R>;
    type Index = ();

    fn apply(a: Univariate<R>, _: &()) -> Univariate<R> {
        a.derive()
    }
}

impl<R: CommutativeRing> Additive<UnivariateAdd<R>> for UnivariateDerivative<R> {}
impl<R: CommutativeRing> Leibniz<UnivariateAdd<R>, UnivariateMul<R>> for UnivariateDerivative<R> {}
impl<R: CommutativeRing> Commuting for UnivariateDerivative<R> {}

/// `R[x]` with `d/dx`.
impl<R: CommutativeRing> DifferentialRing for UnivariateRing<R> {
    type Derivation = UnivariateDerivative<R>;
}

/// `R[x]` over an integral domain is an integral domain, normalized by the
/// leading coefficient: the normal unit of a nonzero polynomial is the
/// normal unit of its leading coefficient. Over a field the chosen
/// associates are the monic polynomials.
impl<R: IntegralDomain> IntegralDomain for UnivariateRing<R> {
    fn normal_unit(a: &Univariate<R>) -> Univariate<R> {
        match a.leading() {
            Some(leading) => Univariate::constant(R::normal_unit(leading)),
            None => Univariate::one(),
        }
    }
}

/// `F[x]` is Euclidean with the degree as its norm.
impl<F: Field> EuclideanDomain for UnivariateRing<F> {
    fn norm(a: &Univariate<F>) -> N {
        N::from(a.degree().unwrap_or(0))
    }

    fn div_rem(a: Univariate<F>, b: &Univariate<F>) -> (Univariate<F>, Univariate<F>) {
        a.div_rem(b)
    }
}

/// The chosen residues of `F[x]` modulo `b` are the polynomials of degree
/// less than that of `b`, one in each class.
impl<F: Field> ResidueSystem for UnivariateRing<F> {
    fn div_residue(a: Univariate<F>, b: &Univariate<F>) -> (Univariate<F>, Univariate<F>) {
        a.div_rem(b)
    }
}

/// The same polynomial, in the symbol `x`.
impl<R: CommutativeRing> From<Univariate<R>> for Polynomial<R> {
    fn from(univariate: Univariate<R>) -> Self {
        let x = Symbol::new("x");
        univariate
            .0
            .into_iter()
            .enumerate()
            .map(|(exponent, coefficient)| {
                let monomial = NonZeroUsize::new(exponent).map_or(Monomial::ONE, |exponent| {
                    Monomial(BTreeMap::from([(x.clone(), exponent)]))
                });
                (monomial, coefficient)
            })
            .collect()
    }
}

/// A polynomial in at most one symbol, read as a polynomial in that symbol.
/// One in two or more symbols is refused with the second of them in the order
/// symbols sort.
impl<R: CommutativeRing> TryFrom<Polynomial<R>> for Univariate<R> {
    type Error = Symbol<R::Domain>;

    fn try_from(polynomial: Polynomial<R>) -> Result<Self, Self::Error> {
        let symbols: BTreeSet<_> = polynomial
            .terms
            .keys()
            .flat_map(|monomial| monomial.0.keys())
            .collect();
        if let Some(second) = symbols.into_iter().nth(1) {
            return Err(second.clone());
        }

        let mut coefficients = Vec::new();
        for (monomial, coefficient) in polynomial.into_terms() {
            let exponent = monomial.0.into_values().next().map_or(0, NonZeroUsize::get);
            if coefficients.len() <= exponent {
                coefficients.resize(exponent + 1, R::zero());
            }
            coefficients[exponent] = coefficient;
        }
        Ok(Self::new(coefficients))
    }
}

#[cfg(test)]
mod tests {
    use eqn_algebra::field::{Fp, PrimeField};
    use eqn_algebra::ring::Ring;
    use eqn_algebra::ring::domain::GcdDomain;

    use super::*;

    type F = PrimeField<3>;
    type P = Univariate<F>;
    type Poly = UnivariateRing<F>;

    fn poly<const N: usize>(coefficients: [u64; N]) -> P {
        P::new(coefficients.map(Fp::new).to_vec())
    }

    fn below_degree(bound: u32) -> Vec<P> {
        (0..3u64.pow(bound))
            .map(|i| P::new((0..bound).map(|k| Fp::new(i / 3u64.pow(k))).collect()))
            .collect()
    }

    #[test]
    fn addition_and_multiplication_are_associative_and_commutative() {
        let samples = below_degree(3);
        for a in &samples {
            for b in &samples {
                assert_eq!(
                    Poly::add(a.clone(), b.clone()),
                    Poly::add(b.clone(), a.clone())
                );
                assert_eq!(
                    Poly::multiply(a.clone(), b.clone()),
                    Poly::multiply(b.clone(), a.clone())
                );
                for c in &samples {
                    assert_eq!(
                        Poly::add(Poly::add(a.clone(), b.clone()), c.clone()),
                        Poly::add(a.clone(), Poly::add(b.clone(), c.clone()))
                    );
                    assert_eq!(
                        Poly::multiply(Poly::multiply(a.clone(), b.clone()), c.clone()),
                        Poly::multiply(a.clone(), Poly::multiply(b.clone(), c.clone()))
                    );
                }
            }
        }
    }

    #[test]
    fn zero_and_one_are_identities_and_negation_is_the_additive_inverse() {
        for a in below_degree(3) {
            assert_eq!(Poly::add(a.clone(), Poly::zero()), a);
            assert_eq!(Poly::multiply(a.clone(), Poly::one()), a);
            assert_eq!(Poly::add(a.clone(), Poly::negate(a)), Poly::zero());
        }
    }

    #[test]
    fn multiplication_distributes_over_addition() {
        let samples = below_degree(3);
        for a in &samples {
            for b in &samples {
                for c in &samples {
                    assert_eq!(
                        Poly::multiply(a.clone(), Poly::add(b.clone(), c.clone())),
                        Poly::add(
                            Poly::multiply(a.clone(), b.clone()),
                            Poly::multiply(a.clone(), c.clone())
                        )
                    );
                }
            }
        }
    }

    #[test]
    fn gcd_is_the_shared_factor_made_monic() {
        let shared = poly([1, 1]);
        let a = &shared * &poly([2, 1]);
        let b = &shared * &poly([0, 2]);

        assert_eq!(Poly::gcd(a.clone(), b), shared);
        assert_eq!(Poly::gcd(a.clone(), P::zero()), Poly::gcd(a.clone(), a));
        assert_eq!(Poly::gcd(P::zero(), P::zero()), P::zero());
    }

    #[test]
    fn every_polynomial_normalizes_to_a_monic_associate() {
        for a in below_degree(3).into_iter().filter(|a| !a.is_zero()) {
            let normalized = Poly::normalize(a.clone());
            assert_eq!(normalized.leading(), Some(&Fp::one()));
            assert_eq!(Poly::normalize(Poly::negate(a.clone())), normalized);
            assert_eq!(Poly::normalize(&a * &poly([2])), normalized);
        }
        assert_eq!(Poly::normalize(P::zero()), P::zero());
    }

    #[test]
    fn division_recovers_the_dividend_with_a_remainder_of_lower_degree() {
        let divisors: Vec<_> = below_degree(3)
            .into_iter()
            .filter(|b| !b.is_zero())
            .collect();
        for a in below_degree(4) {
            for b in &divisors {
                let (quotient, remainder) = Poly::div_rem(a.clone(), b);
                assert_eq!(
                    Poly::add(Poly::multiply(quotient, b.clone()), remainder.clone()),
                    a
                );
                assert!(remainder.is_zero() || Poly::norm(&remainder) < Poly::norm(b));
            }
        }
    }

    #[test]
    fn the_residue_of_a_polynomial_is_the_same_throughout_its_class() {
        let divisors: Vec<_> = below_degree(3)
            .into_iter()
            .filter(|b| !b.is_zero())
            .collect();
        for a in below_degree(3) {
            for b in &divisors {
                let (quotient, residue) = Poly::div_residue(a.clone(), b);
                assert_eq!(
                    Poly::add(Poly::multiply(quotient, b.clone()), residue.clone()),
                    a
                );
                assert!(residue.is_zero() || Poly::norm(&residue) < Poly::norm(b));
                assert_eq!(
                    Poly::div_residue(a.clone(), &Poly::normalize(b.clone())).1,
                    residue
                );
                for c in below_degree(2) {
                    let shifted = Poly::add(a.clone(), Poly::multiply(c, b.clone()));
                    assert_eq!(Poly::div_residue(shifted, b).1, residue);
                }
            }
        }
    }

    #[test]
    fn a_product_has_no_zero_factor_unless_one_factor_is_zero() {
        let nonzero: Vec<_> = below_degree(3)
            .into_iter()
            .filter(|a| !a.is_zero())
            .collect();
        for a in &nonzero {
            for b in &nonzero {
                assert!(!Poly::multiply(a.clone(), b.clone()).is_zero());
            }
        }
    }

    #[test]
    fn evaluation_is_a_ring_map_that_finds_roots() {
        let points = [0, 1, 2].map(Fp::new);
        let samples = below_degree(3);
        for a in &samples {
            for b in &samples {
                for point in points {
                    assert_eq!(
                        (a.clone() + b.clone()).eval(point),
                        a.eval(point) + b.eval(point)
                    );
                    assert_eq!((a * b).eval(point), a.eval(point) * b.eval(point));
                }
            }
        }

        let x_squared_minus_one = poly([2, 0, 1]);
        assert_eq!(x_squared_minus_one.eval(Fp::new(1)), Fp::zero());
        assert_eq!(x_squared_minus_one.eval(Fp::new(2)), Fp::zero());
        assert_ne!(x_squared_minus_one.eval(Fp::new(0)), Fp::zero());
    }

    #[test]
    fn formal_derivative_satisfies_leibniz_and_vanishes_on_x_cubed() {
        let samples = below_degree(3);
        for a in &samples {
            for b in &samples {
                assert_eq!(
                    (a * b).derive(),
                    &a.clone().derive() * b + a * &b.clone().derive()
                );
            }
        }
        assert_eq!(poly([0, 0, 0, 1]).derive(), P::zero());
    }

    #[test]
    fn conversion_to_a_polynomial_in_x_and_back_is_the_identity() {
        assert_eq!(
            Polynomial::from(poly([1, 2, 1])),
            "x^2 + 2 x + 1".parse::<Polynomial<F>>().unwrap()
        );
        for a in below_degree(3) {
            assert_eq!(P::try_from(Polynomial::from(a.clone())), Ok(a));
        }
        let in_t: Polynomial<F> = "t^2 + 1".parse().unwrap();
        assert_eq!(P::try_from(in_t), Ok(poly([1, 0, 1])));
    }

    #[test]
    fn a_polynomial_in_two_symbols_is_refused_with_the_second_symbol() {
        let refused = |src: &str| P::try_from(src.parse::<Polynomial<F>>().unwrap());

        assert_eq!(refused("x y + 1"), Err(Symbol::new("y")));
        assert_eq!(refused("z + y + x"), Err(Symbol::new("y")));
        assert_eq!(refused("y^2 + z"), Err(Symbol::new("z")));
    }
}
