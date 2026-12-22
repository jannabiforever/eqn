//! Ore polynomial rings `K[\partial; \sigma, \delta]`: linear differential
//! and difference operators with coefficients in a field `K`, which do not
//! commute with their coefficients.
//!
//! # Mental model
//!
//! An operator `a_0 + a_1 \partial + ... + a_n \partial^n` is a polynomial
//! in a symbol `\partial` whose coefficients sit on the left, and the one
//! difference from an ordinary polynomial is that `\partial` does not
//! commute with them: `\partial a = \sigma(a) \partial + \delta(a)`. With
//! `\sigma` the identity and `\delta` the derivative this is the Leibniz
//! rule, so `\partial` is `d/dx`. With `\sigma` the shift `x \mapsto x + 1`
//! and `\delta = 0`, it is the shift operator of a recurrence. Operators
//! multiply as composition, so the product `L_1 L_2` applies `L_2` first,
//! and a right factor of `L` has solutions that are solutions of `L`.
//!
//! # Why this shape
//!
//! Differential and difference equations are one algebra with two choices of
//! `(\sigma, \delta)`, and [`SkewDerivation`] is that choice. Right
//! division, gcrd, lclm, and the solvers built on them are written against
//! the skew rule alone, so each exists once and serves both kinds of
//! equation: a theorem about operators is not proved twice.
//!
//! The coefficients are in a field, because division by the leading
//! coefficient is what makes the order a Euclidean norm. Right division
//! with remainder, the gcrd as the last nonzero remainder and so on exist
//! for the same reason as for polynomials in one symbol.
//!
//! # Examples
//!
//! The rule that separates operators from polynomials: `\partial x` is not
//! `x \partial`.
//!
//! ```
//! use eqn_algebra::field::fraction::{Frac, Fraction, FractionField};
//! use eqn_algebra::number::{QAdd, QMul};
//! use eqn_core::quotient::Quotient;
//! use eqn_poly::Polynomial;
//! use eqn_poly::ore::{Differentiation, OrePolynomial};
//! use eqn_poly::univariate::{Univariate, UnivariateRing};
//!
//! type Rationals = (QAdd, QMul);
//! type Function = Frac<UnivariateRing<Rationals>>;
//! type D = Differentiation<FractionField<UnivariateRing<Rationals>>>;
//!
//! fn function(numerator: &str) -> Function {
//!     let p =
//!         |s: &str| Univariate::try_from(s.parse::<Polynomial<Rationals>>().unwrap()).unwrap();
//!     Quotient::new(Fraction::new(p(numerator), p("1")))
//! }
//!
//! let d = OrePolynomial::<D>::indeterminate();
//! let x = OrePolynomial::<D>::coefficient(function("x"));
//!
//! // D x = x D + 1, and an operator acts on a function by differentiating.
//! assert_eq!(
//!     d.clone() * x.clone(),
//!     OrePolynomial::new(vec![function("1"), function("x")])
//! );
//! assert_eq!(d.apply(function("x^3")), function("3 x^2"));
//! ```
//!
//! The least common left multiple has the solutions of both operators as
//! its own. The solutions of `D` are the constants and those of
//! `D - 1/x` are the multiples of `x`, so the lclm is the operator of order
//! two annihilating `1` and `x`, namely `D^2`:
//!
//! ```
//! use eqn_algebra::field::fraction::{Frac, Fraction, FractionField};
//! use eqn_algebra::number::{QAdd, QMul};
//! use eqn_core::quotient::Quotient;
//! use eqn_poly::Polynomial;
//! use eqn_poly::ore::{Differentiation, OrePolynomial};
//! use eqn_poly::univariate::{Univariate, UnivariateRing};
//!
//! type Rationals = (QAdd, QMul);
//! type Function = Frac<UnivariateRing<Rationals>>;
//! type D = Differentiation<FractionField<UnivariateRing<Rationals>>>;
//!
//! fn function(numerator: &str, denominator: &str) -> Function {
//!     let p =
//!         |s: &str| Univariate::try_from(s.parse::<Polynomial<Rationals>>().unwrap()).unwrap();
//!     Quotient::new(Fraction::new(p(numerator), p(denominator)))
//! }
//!
//! let d = OrePolynomial::<D>::indeterminate();
//! let multiples_of_x = OrePolynomial::new(vec![function("-1", "x"), function("1", "1")]);
//!
//! let lclm = d.clone().lclm(multiples_of_x);
//! assert_eq!(lclm, d.clone() * d);
//! ```
//!
//! # See also
//!
//! - [`crate::constant_coefficients`], [`crate::polynomial_solutions`],
//!   [`crate::rational_solutions`], [`crate::kovacic`]: solving `L y = 0` for
//!   operators of increasing generality.
//! - [`DifferentialOperators`], [`RecurrenceOperators`]: the two rings of
//!   operators.
//! - [`crate::univariate`]: the commutative case, `\sigma = \mathrm{id}` and
//!   `\delta = 0`.

use std::fmt;
use std::marker::PhantomData;
use std::ops::{Add, Mul, Neg};

use eqn_algebra::differential::{Derivation, DifferentialField};
use eqn_algebra::field::Field;
use eqn_algebra::field::fraction::{Frac, Fraction, FractionField};
use eqn_algebra::ring::{Ring, RingElem, SemiRing};
use eqn_core::op::BinaryOperator;
use eqn_core::quotient::Quotient;
use eqn_core::set::Set;

use crate::univariate::{Univariate, UnivariateRing};

// ================================================================================
// Skew derivations
// ================================================================================

/// Alias for the coefficients of the operators over `S`.
pub type Coefficient<S> = RingElem<<S as SkewDerivation>::Coefficients>;

/// The data of an Ore extension of a field `K`: an injective endomorphism
/// `\sigma` of `K` and a `\sigma`-derivation `\delta`, an additive map with
/// `\delta(ab) = \sigma(a) \delta(b) + \delta(a) b`. The indeterminate
/// `\partial` then multiplies by the skew rule
/// `\partial a = \sigma(a) \partial + \delta(a)`.
pub trait SkewDerivation {
    /// The name the indeterminate `\partial` is written with.
    const SYMBOL: &'static str;

    /// The field `K` of coefficients.
    type Coefficients: Field;

    /// `\sigma(a)`.
    fn twist(a: Coefficient<Self>) -> Coefficient<Self>;

    /// `\delta(a)`.
    fn derive(a: Coefficient<Self>) -> Coefficient<Self>;

    /// `\partial \cdot a`, the action of the indeterminate on `K` that
    /// makes the operators act on `K`: an additive map with
    /// `\partial \cdot (ab) = \sigma(a) (\partial \cdot b) + \delta(a) b`.
    fn act(a: Coefficient<Self>) -> Coefficient<Self>;
}

/// `\sigma = \mathrm{id}` and `\delta` the derivation of a differential
/// field with one derivation: the operators are the linear differential
/// operators, `\partial a = a \partial + a'`, and `\partial` acts as the
/// derivation.
pub struct Differentiation<K>(PhantomData<K>);

impl<K> SkewDerivation for Differentiation<K>
where
    K: DifferentialField<Derivation: Derivation<Index = ()>>,
{
    const SYMBOL: &'static str = "D";

    type Coefficients = K;

    fn twist(a: RingElem<K>) -> RingElem<K> {
        a
    }

    fn derive(a: RingElem<K>) -> RingElem<K> {
        K::derive(a, &())
    }

    fn act(a: RingElem<K>) -> RingElem<K> {
        K::derive(a, &())
    }
}

/// `\sigma` the shift `a(n) \mapsto a(n + 1)` of the rational functions
/// `F(n)` and `\delta = 0`: the operators are the linear recurrence
/// operators, `S a(n) = a(n + 1) S`, and `S` acts as the shift.
pub struct Shift<F>(PhantomData<F>);

impl<F: Field> Shift<F> {
    /// `p(n + 1)`.
    fn shifted(p: &Univariate<F>) -> Univariate<F> {
        let step = Univariate::x() + Univariate::one();
        p.coefficients()
            .iter()
            .rev()
            .fold(Univariate::zero(), |shifted, c| {
                shifted * step.clone() + Univariate::constant(c.clone())
            })
    }
}

impl<F: Field> SkewDerivation for Shift<F> {
    const SYMBOL: &'static str = "S";

    type Coefficients = FractionField<UnivariateRing<F>>;

    fn twist(a: Frac<UnivariateRing<F>>) -> Frac<UnivariateRing<F>> {
        let fraction = a.into_representative();
        Quotient::new(Fraction::new(
            Self::shifted(fraction.numerator()),
            Self::shifted(fraction.denominator()),
        ))
    }

    fn derive(_: Frac<UnivariateRing<F>>) -> Frac<UnivariateRing<F>> {
        Self::Coefficients::zero()
    }

    fn act(a: Frac<UnivariateRing<F>>) -> Frac<UnivariateRing<F>> {
        Self::twist(a)
    }
}

// ================================================================================
// Operators
// ================================================================================

/// An element `a_0 + a_1 \partial + ... + a_n \partial^n` of the Ore
/// polynomial ring over `S`, with the coefficients on the left. The
/// coefficients are stored from `a_0` up with no trailing zero, so
/// equality of values is equality of operators.
#[derive_where::derive_where(Clone, Debug, Eq, PartialEq; Coefficient<S>)]
pub struct OrePolynomial<S: SkewDerivation>(Vec<Coefficient<S>>);

impl<S: SkewDerivation> Set for OrePolynomial<S> {}

impl<S: SkewDerivation> OrePolynomial<S> {
    /// `a_0 + a_1 \partial + ...` from its coefficients, lowest first.
    pub fn new(mut coefficients: Vec<Coefficient<S>>) -> Self {
        while coefficients
            .last()
            .is_some_and(|c| *c == S::Coefficients::zero())
        {
            coefficients.pop();
        }
        Self(coefficients)
    }

    /// The zero operator.
    pub fn zero() -> Self {
        Self(Vec::new())
    }

    /// The identity operator.
    pub fn one() -> Self {
        Self::coefficient(S::Coefficients::one())
    }

    /// The operator of multiplication by `a`.
    pub fn coefficient(a: Coefficient<S>) -> Self {
        Self::new(vec![a])
    }

    /// The indeterminate `\partial`.
    pub fn indeterminate() -> Self {
        Self(vec![S::Coefficients::zero(), S::Coefficients::one()])
    }

    /// The coefficients, lowest first.
    pub fn coefficients(&self) -> &[Coefficient<S>] {
        &self.0
    }

    /// The order: the highest power of `\partial`, or `None` for zero.
    pub fn order(&self) -> Option<usize> {
        self.0.len().checked_sub(1)
    }

    /// The image of `f` under the operator, with `\partial` acting by
    /// [`SkewDerivation::act`].
    pub fn apply(&self, f: Coefficient<S>) -> Coefficient<S> {
        let mut power = f;
        let mut image = S::Coefficients::zero();
        for a in &self.0 {
            image =
                S::Coefficients::add(image, S::Coefficients::multiply(a.clone(), power.clone()));
            power = S::act(power);
        }
        image
    }

    /// `\partial \cdot self`, by the skew rule on each term:
    /// `\partial a \partial^i = \sigma(a) \partial^{i+1} + \delta(a)
    /// \partial^i`.
    fn raised(&self) -> Self {
        let mut raised = vec![S::Coefficients::zero(); self.0.len() + 1];
        for (i, a) in self.0.iter().enumerate() {
            raised[i] = S::Coefficients::add(raised[i].clone(), S::derive(a.clone()));
            raised[i + 1] = S::twist(a.clone());
        }
        Self::new(raised)
    }

    /// `a \cdot self`.
    fn scaled(&self, a: &Coefficient<S>) -> Self {
        Self::new(
            self.0
                .iter()
                .map(|c| S::Coefficients::multiply(a.clone(), c.clone()))
                .collect(),
        )
    }

    /// `self \cdot other`: the sum of `a_i \partial^i \cdot other`.
    fn composed(&self, other: Self) -> Self {
        let mut power = other;
        let mut product = Self::zero();
        for a in &self.0 {
            product = product + power.scaled(a);
            power = power.raised();
        }
        product
    }

    /// The left multiple by a coefficient with leading coefficient one;
    /// zero stays zero.
    pub fn monic(self) -> Self {
        match self.0.last() {
            Some(lead) => self.scaled(&S::Coefficients::invert(lead.clone())),
            None => self,
        }
    }

    /// Right division: the one pair `(q, r)` with `self = q \cdot divisor + r`
    /// and the order of `r` below that of `divisor`.
    ///
    /// # Panics
    ///
    /// Panics if `divisor` is zero.
    pub fn right_div_rem(self, divisor: &Self) -> (Self, Self) {
        let order = divisor.order().expect("division by the zero operator");
        let mut quotient = Self::zero();
        let mut remainder = self;
        while let Some(excess) = remainder.order().and_then(|n| n.checked_sub(order)) {
            // NOTE: `\partial^k \cdot divisor` leads with `\sigma^k` of the
            // leading coefficient of `divisor`.
            let multiple = (0..excess).fold(divisor.clone(), |multiple, _| multiple.raised());
            let lead = S::Coefficients::multiply(
                remainder.0[order + excess].clone(),
                S::Coefficients::invert(multiple.0[order + excess].clone()),
            );
            let mut term = vec![S::Coefficients::zero(); excess + 1];
            term[excess] = lead.clone();
            quotient = quotient + Self::new(term);
            remainder = remainder + -multiple.scaled(&lead);
        }
        (quotient, remainder)
    }

    /// The Euclidean algorithm by right division: the last nonzero
    /// remainder `g`, and `(u, v)` not both zero with
    /// `u \cdot self + v \cdot other = 0`, of the least order.
    fn right_euclid(self, other: Self) -> (Self, (Self, Self)) {
        // NOTE: each row `(r, s, t)` keeps `s \cdot self + t \cdot other = r`.
        let mut previous = (self, Self::one(), Self::zero());
        let mut current = (other, Self::zero(), Self::one());
        while current.0 != Self::zero() {
            let (q, r) = previous.0.clone().right_div_rem(&current.0);
            let next = (
                r,
                previous.1 + -(q.clone() * current.1.clone()),
                previous.2 + -(q * current.2.clone()),
            );
            previous = std::mem::replace(&mut current, next);
        }
        (previous.0, (current.1, current.2))
    }

    /// The greatest common right divisor: the monic operator of the
    /// highest order that divides both on the right. Its solutions are the
    /// common solutions of the two. Zero when both are zero.
    pub fn gcrd(self, other: Self) -> Self {
        self.right_euclid(other).0.monic()
    }

    /// The least common left multiple: the monic operator of the lowest
    /// order that both divide on the right. Its solutions are spanned by
    /// the solutions of the two. Zero when either is zero.
    pub fn lclm(self, other: Self) -> Self {
        if self == Self::zero() || other == Self::zero() {
            return Self::zero();
        }
        let (_, (u, _)) = self.clone().right_euclid(other);
        (u * self).monic()
    }
}

/// The sum of the terms `a_k \partial^k`, highest order first, with the
/// indeterminate written [`SkewDerivation::SYMBOL`] and a coefficient
/// that is not one token in parentheses: `x*D^2 + (x + 1)*D - 1`.
impl<S: SkewDerivation> fmt::Display for OrePolynomial<S>
where
    Coefficient<S>: fmt::Display,
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let one = <S::Coefficients>::one();
        let terms = self.0.iter().enumerate().rev();
        let mut written = false;
        for (order, coefficient) in terms.filter(|(_, c)| **c != <S::Coefficients>::zero()) {
            let power = match order {
                0 => None,
                1 => Some(S::SYMBOL.to_owned()),
                k => Some(format!("{}^{k}", S::SYMBOL)),
            };
            let text = coefficient.to_string();
            let compound = text.contains([' ', '/']);
            let negative = !compound && text.starts_with('-');
            let magnitude = if negative {
                <S::Coefficients>::negate(coefficient.clone())
            } else {
                coefficient.clone()
            };
            let factor = match (compound, magnitude == one) {
                (true, _) => Some(format!("({text})")),
                (false, true) => None,
                (false, false) => Some(magnitude.to_string()),
            };
            let term = match (factor, power) {
                (Some(factor), Some(power)) => format!("{factor}*{power}"),
                (Some(factor), None) => factor,
                (None, Some(power)) => power,
                (None, None) => "1".to_owned(),
            };
            match (written, negative) {
                (false, false) => write!(f, "{term}")?,
                (false, true) => write!(f, "-{term}")?,
                (true, false) => write!(f, " + {term}")?,
                (true, true) => write!(f, " - {term}")?,
            }
            written = true;
        }
        if written { Ok(()) } else { f.write_str("0") }
    }
}

impl<S: SkewDerivation> Add for OrePolynomial<S> {
    type Output = Self;

    fn add(self, other: Self) -> Self {
        let (mut longer, shorter) = match self.0.len() >= other.0.len() {
            true => (self.0, other.0),
            false => (other.0, self.0),
        };
        for (a, b) in longer.iter_mut().zip(shorter) {
            *a = S::Coefficients::add(a.clone(), b);
        }
        Self::new(longer)
    }
}

impl<S: SkewDerivation> Neg for OrePolynomial<S> {
    type Output = Self;

    fn neg(self) -> Self {
        Self(self.0.into_iter().map(S::Coefficients::negate).collect())
    }
}

/// The product of operators is their composition, `self` after `other`.
impl<S: SkewDerivation> Mul for OrePolynomial<S> {
    type Output = Self;

    fn mul(self, other: Self) -> Self {
        self.composed(other)
    }
}

// ================================================================================
// The ring
// ================================================================================

/// Addition of operators.
#[derive(BinaryOperator)]
#[operator(
    domain = OrePolynomial<S>,
    symbol = S::Coefficients::ADD_SYMBOL,
    apply = Add::add,
    identity = OrePolynomial::zero(),
    inverse = Neg::neg,
    inverse_symbol = S::Coefficients::SUB_SYMBOL,
    associative,
    commutative,
)]
pub struct OreAdd<S: SkewDerivation>(PhantomData<S>);

/// Composition of operators: associative, and commutative only when
/// `\sigma` is the identity and `\delta` is zero.
#[derive(BinaryOperator)]
#[operator(
    domain = OrePolynomial<S>,
    symbol = S::Coefficients::MUL_SYMBOL,
    apply = Mul::mul,
    identity = OrePolynomial::one(),
    associative,
)]
pub struct OreMul<S: SkewDerivation>(PhantomData<S>);

/// The Ore polynomial ring `K[\partial; \sigma, \delta]`: the tuple of its
/// operations.
pub type OreRing<S> = (OreAdd<S>, OreMul<S>);

/// The ring of linear differential operators over the differential field
/// `K`.
pub type DifferentialOperators<K> = OreRing<Differentiation<K>>;

/// The ring of linear recurrence operators over `F(n)`.
pub type RecurrenceOperators<F> = OreRing<Shift<F>>;

#[cfg(test)]
mod tests {
    use eqn_algebra::number::{QAdd, QMul};

    use super::*;
    use crate::Polynomial;

    type Rationals = (QAdd, QMul);
    type RationalFunctions = FractionField<UnivariateRing<Rationals>>;
    type Function = Frac<UnivariateRing<Rationals>>;
    type D = Differentiation<RationalFunctions>;
    type S = Shift<Rationals>;

    fn over_q(src: &str) -> Univariate<Rationals> {
        Univariate::try_from(src.parse::<Polynomial<Rationals>>().unwrap()).unwrap()
    }

    fn function(numerator: &str, denominator: &str) -> Function {
        Quotient::new(Fraction::new(over_q(numerator), over_q(denominator)))
    }

    /// The operator with polynomial coefficients, lowest first.
    fn operator<T>(coefficients: &[&str]) -> OrePolynomial<T>
    where
        T: SkewDerivation<Coefficients = RationalFunctions>,
    {
        OrePolynomial::new(coefficients.iter().map(|c| function(c, "1")).collect())
    }

    fn operators<T>() -> Vec<OrePolynomial<T>>
    where
        T: SkewDerivation<Coefficients = RationalFunctions>,
    {
        vec![
            operator(&[]),
            operator(&["x"]),
            operator(&["0", "1"]),
            operator(&["x^2 + 1", "x"]),
            operator(&["1", "0", "x - 2"]),
            OrePolynomial::new(vec![function("1", "x"), function("x", "x + 1")]),
        ]
    }

    fn functions() -> Vec<Function> {
        vec![
            function("0", "1"),
            function("5", "1"),
            function("x^3 - x", "1"),
            function("1", "x"),
            function("x + 1", "x^2 + 2"),
        ]
    }

    fn assert_is_a_ring<T>()
    where
        T: SkewDerivation<Coefficients = RationalFunctions>,
    {
        let samples = operators::<T>();
        for a in &samples {
            assert_eq!(OreRing::<T>::multiply(a.clone(), OreRing::<T>::one()), *a);
            assert_eq!(OreRing::<T>::multiply(OreRing::<T>::one(), a.clone()), *a);
            assert_eq!(
                OreRing::<T>::add(a.clone(), OreRing::<T>::negate(a.clone())),
                OreRing::<T>::zero()
            );
            for b in &samples {
                for c in &samples {
                    assert_eq!(
                        (a.clone() * b.clone()) * c.clone(),
                        a.clone() * (b.clone() * c.clone())
                    );
                    assert_eq!(
                        a.clone() * (b.clone() + c.clone()),
                        a.clone() * b.clone() + a.clone() * c.clone()
                    );
                    assert_eq!(
                        (a.clone() + b.clone()) * c.clone(),
                        a.clone() * c.clone() + b.clone() * c.clone()
                    );
                }
            }
        }
    }

    fn assert_skew_rule<T>()
    where
        T: SkewDerivation<Coefficients = RationalFunctions>,
    {
        for a in functions() {
            assert_eq!(
                OrePolynomial::<T>::indeterminate() * OrePolynomial::coefficient(a.clone()),
                OrePolynomial::new(vec![T::derive(a.clone()), T::twist(a)])
            );
        }
    }

    fn assert_product_is_composition<T>()
    where
        T: SkewDerivation<Coefficients = RationalFunctions>,
    {
        for a in operators::<T>() {
            for b in operators::<T>() {
                for f in functions() {
                    assert_eq!(
                        (a.clone() * b.clone()).apply(f.clone()),
                        a.apply(b.apply(f))
                    );
                }
            }
        }
    }

    fn assert_right_division<T>()
    where
        T: SkewDerivation<Coefficients = RationalFunctions>,
    {
        for a in operators::<T>() {
            for b in operators::<T>().into_iter().skip(1) {
                let (q, r) = a.clone().right_div_rem(&b);
                assert_eq!(q * b.clone() + r.clone(), a);
                assert!(r.order() < b.order());
            }
        }
    }

    fn assert_gcrd_and_lclm<T>()
    where
        T: SkewDerivation<Coefficients = RationalFunctions>,
    {
        let zero = OrePolynomial::<T>::zero();
        for a in operators::<T>().into_iter().skip(1) {
            for b in operators::<T>().into_iter().skip(1) {
                let gcrd = a.clone().gcrd(b.clone());
                let lclm = a.clone().lclm(b.clone());
                for operand in [&a, &b] {
                    assert_eq!(operand.clone().right_div_rem(&gcrd).1, zero);
                    assert_eq!(lclm.clone().right_div_rem(operand).1, zero);
                }
                assert_eq!(
                    lclm.order().unwrap() + gcrd.order().unwrap(),
                    a.order().unwrap() + b.order().unwrap()
                );
            }
        }
    }

    #[test]
    fn operators_print_with_the_highest_order_first() {
        let printed: Vec<String> = operators::<D>().iter().map(ToString::to_string).collect();
        assert_eq!(
            printed,
            [
                "0",
                "x",
                "D",
                "x*D + (x^2 + 1)",
                "(x - 2)*D^2 + 1",
                "(x/(x + 1))*D + (1/x)"
            ]
        );
        assert_eq!(operator::<S>(&["-1", "-1", "1"]).to_string(), "S^2 - S - 1");
        assert_eq!(
            operator::<D>(&["-x", "0", "-1", "-2"]).to_string(),
            "-2*D^3 - D^2 - x"
        );
    }

    #[test]
    fn differential_operators_form_a_ring() {
        assert_is_a_ring::<D>();
    }

    #[test]
    fn recurrence_operators_form_a_ring() {
        assert_is_a_ring::<S>();
    }

    #[test]
    fn the_indeterminate_passes_a_coefficient_by_the_skew_rule() {
        assert_skew_rule::<D>();
        assert_skew_rule::<S>();
    }

    #[test]
    fn the_derivative_passes_x_leaving_one_behind() {
        let (d, x) = (operator::<D>(&["0", "1"]), operator::<D>(&["x"]));

        assert_eq!(d.clone() * x.clone(), x * d + OrePolynomial::one());
    }

    #[test]
    fn the_shift_passes_n_as_n_plus_one() {
        let (s, n) = (operator::<S>(&["0", "1"]), operator::<S>(&["x"]));

        assert_eq!(s.clone() * n, operator(&["x + 1"]) * s);
    }

    #[test]
    fn the_product_of_operators_acts_as_their_composition() {
        assert_product_is_composition::<D>();
        assert_product_is_composition::<S>();
    }

    #[test]
    fn right_division_leaves_a_remainder_of_lower_order() {
        assert_right_division::<D>();
        assert_right_division::<S>();
    }

    #[test]
    fn gcrd_divides_both_and_lclm_is_divided_by_both() {
        assert_gcrd_and_lclm::<D>();
        assert_gcrd_and_lclm::<S>();
    }

    #[test]
    fn the_gcrd_annihilates_the_common_solutions() {
        // NOTE: `x` solves `x y' - y = 0` and `y'' = 0`, and spans their
        // common solutions.
        let first = operator::<D>(&["0 - 1", "x"]);
        let second = operator::<D>(&["0", "0", "1"]);

        assert_eq!(
            first.clone().gcrd(second),
            OrePolynomial::new(vec![
                RationalFunctions::negate(function("1", "x")),
                function("1", "1")
            ])
        );
        assert_eq!(first.apply(function("x", "1")), function("0", "1"));
    }

    #[test]
    fn the_lclm_annihilates_the_solutions_of_both() {
        // NOTE: `y' = 0` has the solution `1` and `x y' - y = 0` has `x`.
        let lclm = operator::<D>(&["0", "1"]).lclm(operator::<D>(&["0 - 1", "x"]));

        assert_eq!(lclm, operator(&["0", "0", "1"]));
        assert_eq!(lclm.apply(function("3 x + 2", "1")), function("0", "1"));
    }

    #[test]
    fn a_recurrence_operator_annihilates_its_sequence() {
        // NOTE: `a(n) = n` satisfies `n a(n + 1) - (n + 1) a(n) = 0`.
        let recurrence = operator::<S>(&["0 - x - 1", "x"]);

        assert_eq!(recurrence.apply(function("x", "1")), function("0", "1"));
    }
}
