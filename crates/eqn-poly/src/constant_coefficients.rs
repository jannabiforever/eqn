//! Linear differential and recurrence equations with constant
//! coefficients, solved from the roots of the characteristic polynomial.
//!
//! # Mental model
//!
//! Applying `\partial` to `e^{r x}` multiplies it by `r`, so an operator
//! with constant coefficients acts on `e^{r x}` as the polynomial in `\partial`
//! it is, evaluated at `r`: `L e^{r x} = \chi(r) e^{r x}`. The exponentials
//! that solve `L y = 0` are therefore the roots of the characteristic
//! polynomial `\chi`, and a root of multiplicity `m` contributes `x^j e^{r x}`
//! for `j < m`. For a recurrence the shift multiplies `r^k` by `r`, and
//! the same polynomial gives the sequences `k^j r^k`.
//!
//! # Why this shape
//!
//! The differential equation and the recurrence share their code, because
//! the characteristic polynomial and its roots are all that either needs
//! and both are operators over the same ring. What differs is only how a
//! root is read, as `e^{r x}` or as `r^k`, which is
//! [`ExponentialSolutions::functions`] against
//! [`ExponentialSolutions::sequences`].
//!
//! The roots are found in the coefficient field `F`, and a root outside it is
//! simply not there. A solution space says whether it is complete,
//! [`ExponentialSolutions::is_complete`], and so a short list is never
//! mistaken for the whole space. Passing to the algebraic numbers
//! completes it.
//!
//! # Examples
//!
//! The roots of `\chi = x^2 - 3 x + 2` are `1` and `2`, and the multiple
//! root of `x^2 - 2 x + 1` gives a polynomial factor:
//!
//! ```
//! use eqn_algebra::field::fraction::{Fraction, FractionField};
//! use eqn_algebra::number::{QAdd, QMul};
//! use eqn_core::quotient::Quotient;
//! use eqn_poly::Polynomial;
//! use eqn_poly::ore::{Differentiation, OrePolynomial};
//! use eqn_poly::univariate::{Univariate, UnivariateRing};
//!
//! type Rationals = (QAdd, QMul);
//! type D = Differentiation<FractionField<UnivariateRing<Rationals>>>;
//!
//! // The operator whose characteristic polynomial is `src`.
//! fn operator(src: &str) -> OrePolynomial<D> {
//!     let p = Univariate::try_from(src.parse::<Polynomial<Rationals>>().unwrap()).unwrap();
//!     OrePolynomial::new(
//!         p.into_coefficients()
//!             .into_iter()
//!             .map(|c| Quotient::new(Fraction::integral(Univariate::constant(c))))
//!             .collect(),
//!     )
//! }
//!
//! let distinct = operator("x^2 - 3 x + 2").exponential_solutions().unwrap();
//! assert_eq!(distinct.functions("x").to_string(), "{exp(x), exp(2*x)}");
//!
//! let repeated = operator("x^2 - 2 x + 1").exponential_solutions().unwrap();
//! assert_eq!(repeated.functions("x").to_string(), "{exp(x), x*exp(x)}");
//! ```
//!
//! The Fibonacci recurrence `u(k + 2) = u(k + 1) + u(k)` has no rational
//! root, so over the rationals the answer is empty and says it is
//! incomplete; over the algebraic numbers it is the two powers of the
//! golden ratio and its conjugate:
//!
//! ```
//! use eqn_algebra::field::fraction::{Fraction, FractionField};
//! use eqn_algebra::number::{QAdd, QMul};
//! use eqn_core::quotient::Quotient;
//! use eqn_poly::Polynomial;
//! use eqn_poly::ore::{OrePolynomial, Shift};
//! use eqn_poly::univariate::{Univariate, UnivariateRing};
//!
//! type Rationals = (QAdd, QMul);
//!
//! let characteristic = "x^2 - x - 1".parse::<Polynomial<Rationals>>().unwrap();
//! let characteristic = Univariate::try_from(characteristic).unwrap();
//! let recurrence = OrePolynomial::<Shift<Rationals>>::new(
//!     characteristic
//!         .into_coefficients()
//!         .into_iter()
//!         .map(|c| Quotient::new(Fraction::integral(Univariate::constant(c))))
//!         .collect::<Vec<_>>(),
//! );
//!
//! let over_q = recurrence.exponential_solutions().unwrap();
//! assert!(!over_q.is_complete());
//!
//! let over_algebraic = recurrence.algebraic_exponential_solutions().unwrap();
//! assert!(over_algebraic.is_complete());
//! assert_eq!(
//!     over_algebraic.sequences("k").to_string(),
//!     "{(1/2 - 1/2*sqrt(5))^k, (1/2 + 1/2*sqrt(5))^k}"
//! );
//! ```
//!
//! # See also
//!
//! - [`crate::ore`]: the operators solved here, and `\partial a` against `a
//!   \partial`.
//! - [`crate::polynomial_solutions`], [`crate::rational_solutions`]: the next
//!   step, coefficients that are not constants.
//! - [`inhomogeneous`], [`system`]: right-hand sides, and first-order systems
//!   `y' = A y`.
//! - [`crate::algebraic`]: the field the roots are completed in.

use std::fmt;

use eqn_algebra::field::Field;
use eqn_algebra::field::fraction::{Frac, Fraction, FractionField};
use eqn_algebra::number::{QAdd, QMul};
use eqn_algebra::ring::domain::UniqueFactorizationDomain;
use eqn_algebra::ring::{RingElem, SemiRing};
use eqn_core::quotient::Quotient;

use crate::algebraic::{Algebraic, AlgebraicNumbers};
use crate::factor::FactorableField;
use crate::ore::{Differentiation, OrePolynomial, Shift, SkewDerivation};
use crate::univariate::{Univariate, UnivariateRing};

pub mod inhomogeneous;
pub mod system;

/// The rational functions `F(x)`, the coefficients of the operators.
type Functions<F> = FractionField<UnivariateRing<F>>;

/// An exponential monomial with the rate `r` and the degree `j`: the
/// function `x^j e^{r x}` as a solution of a differential equation, the
/// sequence `k^j r^k` as a solution of a recurrence, and the function
/// `x^r \log(x)^j` as a solution of an Euler-Cauchy equation.
#[derive_where::derive_where(Clone, Debug, Eq, PartialEq; RingElem<F>)]
pub struct ExponentialMonomial<F: Field> {
    /// The exponent `j` of the variable.
    pub degree: usize,
    /// The rate `r`.
    pub rate: RingElem<F>,
}

/// A space of solutions of a linear equation of order `dimension`, which
/// is the dimension of the space of all its solutions. `basis` is linearly
/// independent and spans all of them when it has `dimension` elements;
/// otherwise the roots of the characteristic polynomial outside `F` leave
/// the rest undetermined.
#[derive_where::derive_where(Clone, Debug, Eq, PartialEq; RingElem<F>)]
pub struct ExponentialSolutions<F: Field> {
    /// Independent solutions.
    pub basis: Vec<ExponentialMonomial<F>>,
    /// The dimension of the space of all solutions.
    pub dimension: usize,
}

impl<F: Field> ExponentialSolutions<F> {
    /// The monomials `(j, r)` for `j` below the multiplicity of each of
    /// `roots`, in a space of the given dimension.
    fn of_roots(roots: Vec<(RingElem<F>, usize)>, dimension: usize) -> Self {
        let basis = roots
            .into_iter()
            .flat_map(|(rate, multiplicity)| {
                (0..multiplicity).map(move |degree| ExponentialMonomial {
                    degree,
                    rate: rate.clone(),
                })
            })
            .collect();
        Self { basis, dimension }
    }

    /// Whether `basis` spans every solution.
    pub fn is_complete(&self) -> bool {
        self.basis.len() == self.dimension
    }
}

/// The basis of an [`ExponentialSolutions`] read as functions of a
/// variable `x`: the set of the `x^j e^{r x}`, written `{exp(2*x),
/// x*exp(2*x)}`, with `...` in the place of the solutions that are left
/// undetermined.
#[derive_where::derive_where(Clone, Debug; RingElem<F>)]
pub struct ExponentialFunctions<'a, F: Field> {
    solutions: &'a ExponentialSolutions<F>,
    variable: &'a str,
}

/// The basis of an [`ExponentialSolutions`] read as sequences in an index
/// `k`: the set of the `k^j r^k`, written `{2^k, k*2^k}`, with `...` in
/// the place of the solutions that are left undetermined.
#[derive_where::derive_where(Clone, Debug; RingElem<F>)]
pub struct ExponentialSequences<'a, F: Field> {
    solutions: &'a ExponentialSolutions<F>,
    index: &'a str,
}

/// The basis of an [`ExponentialSolutions`] read as functions of a
/// variable `x` that solve an Euler-Cauchy equation: the set of the
/// `x^r \log(x)^j`, written `{x^2, x^2*log(x)}`, with `...` in the place of
/// the solutions that are left undetermined.
#[derive_where::derive_where(Clone, Debug; RingElem<F>)]
pub struct ExponentialPowers<'a, F: Field> {
    solutions: &'a ExponentialSolutions<F>,
    variable: &'a str,
}

impl<F: Field> ExponentialMonomial<F>
where
    RingElem<F>: fmt::Display,
{
    /// The power `base^degree`, which is nothing for the degree zero.
    fn power(&self, base: &str) -> Option<String> {
        match self.degree {
            0 => None,
            1 => Some(base.to_owned()),
            j => Some(format!("{base}^{j}")),
        }
    }

    /// The product of the factors that are present, which is `1` when
    /// there is none.
    fn product(factors: [Option<String>; 2]) -> String {
        let factors: Vec<String> = factors.into_iter().flatten().collect();
        if factors.is_empty() {
            "1".to_owned()
        } else {
            factors.join("*")
        }
    }

    /// `x^j e^{r x}` in the variable `x`, without the factors that are one.
    fn function(&self, variable: &str) -> String {
        let rate = self.rate.to_string();
        let exponential = if self.rate == F::zero() {
            None
        } else if self.rate == F::one() {
            Some(format!("exp({variable})"))
        } else if self.rate == F::negate(F::one()) {
            Some(format!("exp(-{variable})"))
        } else if rate.contains(' ') {
            Some(format!("exp(({rate})*{variable})"))
        } else {
            Some(format!("exp({rate}*{variable})"))
        };
        Self::product([self.power(variable), exponential])
    }

    /// `k^j r^k` in the index `k`, without the factors that are one.
    fn sequence(&self, index: &str) -> String {
        let rate = self.rate.to_string();
        let geometric = if self.rate == F::one() {
            None
        } else if rate.contains([' ', '+', '-', '*', '/']) {
            Some(format!("({rate})^{index}"))
        } else {
            Some(format!("{rate}^{index}"))
        };
        Self::product([self.power(index), geometric])
    }

    /// `x^r \log(x)^j` in the variable `x`, without the factors that are
    /// one.
    fn logarithmic(&self, variable: &str) -> String {
        let rate = self.rate.to_string();
        let power = if self.rate == F::zero() {
            None
        } else if self.rate == F::one() {
            Some(variable.to_owned())
        } else if rate.contains([' ', '+', '-', '*', '/']) {
            Some(format!("{variable}^({rate})"))
        } else {
            Some(format!("{variable}^{rate}"))
        };
        Self::product([power, self.power(&format!("log({variable})"))])
    }

    /// The sum of the `coefficient \cdot factor`, written without the
    /// coefficients and the factors that are one and with a compound
    /// coefficient in parentheses; `0` for the empty sum.
    fn sum(terms: impl IntoIterator<Item = (RingElem<F>, String)>) -> String {
        let mut sum = String::new();
        for (coefficient, factor) in terms {
            let coefficient = coefficient.to_string();
            let (negative, magnitude) = match coefficient.strip_prefix('-') {
                _ if coefficient.contains(' ') => (false, format!("({coefficient})")),
                Some(magnitude) => (true, magnitude.to_owned()),
                None => (false, coefficient),
            };
            let term = match (magnitude.as_str(), factor.as_str()) {
                (_, "1") => magnitude,
                ("1", _) => factor,
                _ => format!("{magnitude}*{factor}"),
            };
            sum += match (sum.is_empty(), negative) {
                (true, true) => "-",
                (true, false) => "",
                (false, true) => " - ",
                (false, false) => " + ",
            };
            sum += &term;
        }
        if sum.is_empty() { "0".to_owned() } else { sum }
    }
}

impl<F: Field> Univariate<F> {
    /// `self(inner)`, by Horner's rule.
    fn composed(&self, inner: &Self) -> Self {
        self.coefficients()
            .iter()
            .rev()
            .fold(Self::zero(), |composed, c| {
                composed * inner.clone() + Self::constant(c.clone())
            })
    }

    /// The inverse of `n \cdot 1` in `F`, or `None` when it is zero.
    fn reciprocal_of_integer(n: usize) -> Option<RingElem<F>> {
        let integer = F::from_usize(n);
        (integer != F::zero()).then(|| F::invert(integer))
    }

    /// The polynomial in the variable `variable`, lowest term first.
    fn written_in(&self, variable: &str) -> String
    where
        RingElem<F>: fmt::Display,
    {
        let terms = self.coefficients().iter().enumerate();
        ExponentialMonomial::<F>::sum(terms.filter(|(_, c)| **c != F::zero()).map(|(degree, c)| {
            let monomial = ExponentialMonomial::<F> {
                degree,
                rate: F::zero(),
            };
            (c.clone(), monomial.function(variable))
        }))
    }
}

impl<F: Field> ExponentialSolutions<F> {
    /// The basis as functions of `variable`, for a differential equation.
    pub fn functions<'a>(&'a self, variable: &'a str) -> ExponentialFunctions<'a, F> {
        ExponentialFunctions {
            solutions: self,
            variable,
        }
    }

    /// The basis as sequences in `index`, for a recurrence.
    pub fn sequences<'a>(&'a self, index: &'a str) -> ExponentialSequences<'a, F> {
        ExponentialSequences {
            solutions: self,
            index,
        }
    }

    /// The basis as functions of `variable` that solve an Euler-Cauchy
    /// equation: the monomials in `t = \log x`, so `x^r \log(x)^j`.
    pub fn powers<'a>(&'a self, variable: &'a str) -> ExponentialPowers<'a, F> {
        ExponentialPowers {
            solutions: self,
            variable,
        }
    }

    /// The set of `elements`, with `...` after them when the basis does
    /// not span every solution.
    fn write(&self, elements: Vec<String>, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let rest = (!self.is_complete()).then(|| "...".to_owned());
        let elements: Vec<String> = elements.into_iter().chain(rest).collect();
        write!(f, "{{{}}}", elements.join(", "))
    }
}

impl<F: Field> fmt::Display for ExponentialFunctions<'_, F>
where
    RingElem<F>: fmt::Display,
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let elements = self.solutions.basis.iter();
        self.solutions
            .write(elements.map(|m| m.function(self.variable)).collect(), f)
    }
}

impl<F: Field> fmt::Display for ExponentialSequences<'_, F>
where
    RingElem<F>: fmt::Display,
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let elements = self.solutions.basis.iter();
        self.solutions
            .write(elements.map(|m| m.sequence(self.index)).collect(), f)
    }
}

impl<F: Field> fmt::Display for ExponentialPowers<'_, F>
where
    RingElem<F>: fmt::Display,
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let elements = self.solutions.basis.iter();
        self.solutions
            .write(elements.map(|m| m.logarithmic(self.variable)).collect(), f)
    }
}

impl<F, S> OrePolynomial<S>
where
    F: Field,
    S: SkewDerivation<Coefficients = Functions<F>>,
{
    /// The element of `F` that `a` is, when it is a constant function.
    fn constant(a: &Frac<UnivariateRing<F>>) -> Option<RingElem<F>> {
        let fraction = a.clone().into_representative();
        let scalar = |p: &Univariate<F>| match p.coefficients() {
            [] => Some(F::zero()),
            [c] => Some(c.clone()),
            _ => None,
        };
        let (numerator, denominator) = (
            scalar(fraction.numerator())?,
            scalar(fraction.denominator())?,
        );
        Some(F::multiply(numerator, F::invert(denominator)))
    }

    /// The characteristic polynomial `a_0 + a_1 \lambda + ... + a_n \lambda^n`
    /// of `a_0 + a_1 \partial + ... + a_n \partial^n`, or `None` when a
    /// coefficient is not a constant.
    pub fn characteristic(&self) -> Option<Univariate<F>> {
        self.coefficients()
            .iter()
            .map(Self::constant)
            .collect::<Option<Vec<_>>>()
            .map(Univariate::new)
    }
}

impl<F: Field> OrePolynomial<Differentiation<Functions<F>>>
where
    Differentiation<Functions<F>>: SkewDerivation<Coefficients = Functions<F>>,
{
    /// The `(e, c)` with `a = c x^e`, when `a` is a nonzero constant times
    /// a power of `x`.
    fn monomial(a: &Frac<UnivariateRing<F>>) -> Option<(isize, RingElem<F>)> {
        let fraction = a.clone().into_representative();
        let single = |p: &Univariate<F>| {
            let mut terms = p.coefficients().iter().enumerate();
            let mut nonzero = terms.by_ref().filter(|(_, c)| **c != F::zero());
            match (nonzero.next(), nonzero.next()) {
                (Some((exponent, c)), None) => Some((isize::try_from(exponent).ok()?, c.clone())),
                _ => None,
            }
        };
        let (raised, numerator) = single(fraction.numerator())?;
        let (lowered, denominator) = single(fraction.denominator())?;
        Some((
            raised - lowered,
            F::multiply(numerator, F::invert(denominator)),
        ))
    }

    /// For an Euler-Cauchy operator `x^s \sum_i c_i x^i \partial^i`, with
    /// constants `c_i` and an integer `s`: the weight `s` and the operator
    /// `P(\partial)` with the constant coefficients of
    /// `P(\lambda) = \sum_i c_i \lambda (\lambda - 1) \cdots (\lambda - i +
    /// 1)`, so that `self = x^s P(x \partial)`. `None` for zero and for
    /// every other operator.
    ///
    /// In `t = \log x` the operator `x \partial` is the derivative by `t`,
    /// so `y(x)` solves `self \cdot y = f(x)` exactly when `z(t) = y(e^t)`
    /// solves `P \cdot z = e^{-s t} f(e^t)`: a solution `t^j e^{r t}` of
    /// `P` is the solution `x^r \log(x)^j` of `self`.
    pub fn euler_cauchy_form(&self) -> Option<(isize, Self)> {
        let mut weight = None;
        let mut indicial = Univariate::<F>::zero();
        let mut falling = Univariate::<F>::one();
        for (i, a) in self.coefficients().iter().enumerate() {
            if *a != Functions::<F>::zero() {
                let (exponent, c) = Self::monomial(a)?;
                let excess = exponent - isize::try_from(i).ok()?;
                if *weight.get_or_insert(excess) != excess {
                    return None;
                }
                indicial = indicial + Univariate::constant(c) * falling.clone();
            }
            falling = falling * (Univariate::x() - Univariate::constant(F::from_usize(i)));
        }
        let constants = indicial
            .into_coefficients()
            .into_iter()
            .map(|c| Quotient::new(Fraction::integral(Univariate::constant(c))))
            .collect();
        Some((weight?, Self::new(constants)))
    }
}

impl<F: FactorableField> Univariate<F> {
    /// The roots in `F` of a nonzero polynomial, with their
    /// multiplicities.
    fn roots_in_the_field(self) -> Vec<(RingElem<F>, usize)> {
        UnivariateRing::<F>::factor(self)
            .factors
            .into_iter()
            .filter_map(|(factor, multiplicity)| match factor.coefficients() {
                // NOTE: the irreducible factors are monic.
                [b, _] => Some((F::negate(b.clone()), multiplicity.get())),
                _ => None,
            })
            .collect()
    }
}

impl<F, S> OrePolynomial<S>
where
    F: FactorableField,
    S: SkewDerivation<Coefficients = Functions<F>>,
{
    /// The roots in `F` of the characteristic polynomial with their
    /// multiplicities, or `None` when the operator is zero or a
    /// coefficient is not a constant.
    fn characteristic_roots(&self) -> Option<Vec<(RingElem<F>, usize)>> {
        let characteristic = self.characteristic()?;
        if characteristic.is_zero() {
            return None;
        }
        Some(characteristic.roots_in_the_field())
    }

    /// The monomials `(j, r)` for `j` below the multiplicity of each of
    /// `roots`.
    fn monomials(roots: Vec<(RingElem<F>, usize)>) -> Vec<ExponentialMonomial<F>> {
        roots
            .into_iter()
            .flat_map(|(rate, multiplicity)| {
                (0..multiplicity).map(move |degree| ExponentialMonomial {
                    degree,
                    rate: rate.clone(),
                })
            })
            .collect()
    }
}

impl<F: FactorableField> OrePolynomial<Differentiation<Functions<F>>>
where
    Differentiation<Functions<F>>: SkewDerivation<Coefficients = Functions<F>>,
{
    /// The solutions of `self \cdot y = 0` for a nonzero operator with
    /// constant coefficients: `x^j e^{r x}` for each root `r` in `F` of the
    /// characteristic polynomial and each `j` below its multiplicity.
    /// `None` when the operator is zero or a coefficient is not a
    /// constant.
    pub fn exponential_solutions(&self) -> Option<ExponentialSolutions<F>> {
        Some(ExponentialSolutions {
            basis: Self::monomials(self.characteristic_roots()?),
            dimension: self.order()?,
        })
    }
}

impl<F: FactorableField> OrePolynomial<Shift<F>> {
    /// The solutions of the recurrence `self \cdot u = 0` for a nonzero
    /// operator with constant coefficients: the sequences `k^j r^k` for
    /// each nonzero root `r` in `F` of the characteristic polynomial and
    /// each `j` below its multiplicity. `None` when the operator is zero or
    /// a coefficient is not a constant.
    ///
    /// A root zero of multiplicity `m` stands for the `m` sequences that
    /// vanish from the index `m` on, which are no exponential monomials,
    /// so the basis is then incomplete.
    pub fn exponential_solutions(&self) -> Option<ExponentialSolutions<F>> {
        let roots = self
            .characteristic_roots()?
            .into_iter()
            .filter(|(root, _)| *root != F::zero())
            .collect();
        Some(ExponentialSolutions {
            basis: Self::monomials(roots),
            dimension: self.order()?,
        })
    }
}

impl<S> OrePolynomial<S>
where
    S: SkewDerivation<Coefficients = Functions<(QAdd, QMul)>>,
{
    /// All the complex roots of the characteristic polynomial with their
    /// multiplicities, or `None` when the operator is zero or a
    /// coefficient is not a constant.
    fn algebraic_characteristic_roots(&self) -> Option<Vec<(Algebraic, usize)>> {
        let characteristic = self.characteristic()?;
        if characteristic.is_zero() {
            return None;
        }
        let roots = Algebraic::roots_with_multiplicities_of(&characteristic);
        Some(roots)
    }
}

impl OrePolynomial<Differentiation<Functions<(QAdd, QMul)>>> {
    /// All the solutions of `self \cdot y = 0` for a nonzero operator
    /// with constant rational coefficients: `x^j e^{r x}` for each complex
    /// root `r` of the characteristic polynomial, as an algebraic number,
    /// and each `j` below its multiplicity. The basis is complete. `None`
    /// when the operator is zero or a coefficient is not a constant.
    pub fn algebraic_exponential_solutions(
        &self,
    ) -> Option<ExponentialSolutions<AlgebraicNumbers>> {
        let roots = self.algebraic_characteristic_roots()?;
        Some(ExponentialSolutions::of_roots(roots, self.order()?))
    }
}

impl OrePolynomial<Shift<(QAdd, QMul)>> {
    /// All the exponential solutions of the recurrence `self \cdot u = 0`
    /// for a nonzero operator with constant rational coefficients: the
    /// sequences `k^j r^k` for each nonzero complex root `r` of the
    /// characteristic polynomial, as an algebraic number, and each `j`
    /// below its multiplicity. The basis is complete exactly when zero is
    /// not a root. `None` when the operator is zero or a coefficient is
    /// not a constant.
    pub fn algebraic_exponential_solutions(
        &self,
    ) -> Option<ExponentialSolutions<AlgebraicNumbers>> {
        let roots = self
            .algebraic_characteristic_roots()?
            .into_iter()
            .filter(|(root, _)| *root != Algebraic::zero())
            .collect();
        Some(ExponentialSolutions::of_roots(roots, self.order()?))
    }
}

#[cfg(test)]
mod tests {
    use eqn_algebra::field::fraction::Fraction;
    use eqn_algebra::number::{Q, QAdd, QMul};
    use eqn_algebra::ring::SemiRing;
    use eqn_core::quotient::Quotient;

    use super::*;
    use crate::Polynomial;

    type Rationals = (QAdd, QMul);
    type Function = Frac<UnivariateRing<Rationals>>;
    type D = Differentiation<Functions<Rationals>>;
    type S = Shift<Rationals>;

    fn over_q(src: &str) -> Univariate<Rationals> {
        Univariate::try_from(src.parse::<Polynomial<Rationals>>().unwrap()).unwrap()
    }

    fn function(numerator: &str, denominator: &str) -> Function {
        Quotient::new(Fraction::new(over_q(numerator), over_q(denominator)))
    }

    /// The operator with the characteristic polynomial `src`.
    fn operator<T>(src: &str) -> OrePolynomial<T>
    where
        T: SkewDerivation<Coefficients = Functions<Rationals>>,
    {
        OrePolynomial::new(
            over_q(src)
                .into_coefficients()
                .into_iter()
                .map(|c| Quotient::new(Fraction::integral(Univariate::constant(c))))
                .collect(),
        )
    }

    fn rational(src: &str) -> Q {
        over_q(src).eval(Rationals::zero())
    }

    fn characteristics() -> [&'static str; 6] {
        [
            "x - 2",
            "x^2 - 3 x + 2",
            "x^3 - 3 x^2 + 3 x - 1",
            "(x + 1)^2 (2 x - 1)",
            "x^2 (x - 1)",
            "(x^2 + 1) (x - 3)",
        ]
    }

    /// `e^{-r x} L (x^j e^{r x})`: the operator with `\partial + r` in
    /// place of `\partial`, applied to `x^j`.
    fn twisted_image(
        operator: &OrePolynomial<D>,
        solution: &ExponentialMonomial<Rationals>,
    ) -> Function {
        let rate = Quotient::new(Fraction::integral(Univariate::constant(
            solution.rate.clone(),
        )));
        let step = OrePolynomial::<D>::indeterminate() + OrePolynomial::coefficient(rate);
        let mut power = OrePolynomial::<D>::one();
        let mut twisted = OrePolynomial::<D>::zero();
        for a in operator.coefficients() {
            twisted = twisted + OrePolynomial::coefficient(a.clone()) * power.clone();
            power = step.clone() * power;
        }
        let monomial = (0..solution.degree).fold(Univariate::one(), |p, _| p * Univariate::x());
        twisted.apply(Quotient::new(Fraction::integral(monomial)))
    }

    /// `k^j r^k`.
    fn term(solution: &ExponentialMonomial<Rationals>, k: usize) -> Q {
        let power = |base: Q, exponent: usize| {
            (0..exponent).fold(Rationals::one(), |p, _| {
                Rationals::multiply(p, base.clone())
            })
        };
        Rationals::multiply(
            power(Rationals::from_usize(k), solution.degree),
            power(solution.rate.clone(), k),
        )
    }

    #[test]
    fn solutions_print_as_functions_and_as_sequences() {
        let double = operator::<D>("x^2 - 4*x + 4")
            .exponential_solutions()
            .unwrap();
        assert_eq!(double.functions("x").to_string(), "{exp(2*x), x*exp(2*x)}");
        assert_eq!(double.sequences("k").to_string(), "{2^k, k*2^k}");
        let mixed = operator::<D>("x^3 * (x - 1) * (x + 1) * (2*x - 1)")
            .exponential_solutions()
            .unwrap();
        assert_eq!(
            mixed.functions("t").to_string(),
            "{exp(t), exp(1/2*t), exp(-t), 1, t, t^2}"
        );
        let shifted = operator::<S>("(x - 1)^2 * (x + 2) * (2*x - 1)")
            .exponential_solutions()
            .unwrap();
        assert_eq!(
            shifted.sequences("n").to_string(),
            "{(-2)^n, (1/2)^n, 1, n}"
        );
        let partial = operator::<D>("(x^2 - 2) * (x - 3)")
            .exponential_solutions()
            .unwrap();
        assert_eq!(partial.functions("x").to_string(), "{exp(3*x), ...}");
        let algebraic = operator::<D>("(x^2 - 2) * (x^2 + 1)")
            .algebraic_exponential_solutions()
            .unwrap();
        assert_eq!(
            algebraic.functions("x").to_string(),
            "{exp(-sqrt(2)*x), exp(-i*x), exp(i*x), exp(sqrt(2)*x)}"
        );
        let golden = operator::<S>("x^2 - x - 1")
            .algebraic_exponential_solutions()
            .unwrap();
        assert_eq!(
            golden.sequences("n").to_string(),
            "{(1/2 - 1/2*sqrt(5))^n, (1/2 + 1/2*sqrt(5))^n}"
        );
    }

    #[test]
    fn every_exponential_solution_of_a_differential_equation_is_annihilated() {
        for src in characteristics() {
            let operator = operator::<D>(src);
            for solution in operator.exponential_solutions().unwrap().basis {
                assert_eq!(
                    twisted_image(&operator, &solution),
                    function("0", "1"),
                    "{src}: {solution:?}"
                );
            }
        }
    }

    #[test]
    fn every_exponential_solution_of_a_recurrence_satisfies_it() {
        for src in characteristics() {
            let coefficients = over_q(src).into_coefficients();
            for solution in operator::<S>(src).exponential_solutions().unwrap().basis {
                for k in 0..6 {
                    let image =
                        coefficients
                            .iter()
                            .enumerate()
                            .fold(Rationals::zero(), |sum, (i, a)| {
                                Rationals::add(
                                    sum,
                                    Rationals::multiply(a.clone(), term(&solution, k + i)),
                                )
                            });
                    assert_eq!(image, Rationals::zero(), "{src}: {solution:?} at {k}");
                }
            }
        }
    }

    #[test]
    fn the_solutions_are_complete_exactly_when_the_characteristic_splits() {
        let complete = |src| {
            operator::<D>(src)
                .exponential_solutions()
                .unwrap()
                .is_complete()
        };

        assert!(complete("x^2 - 3 x + 2"));
        assert!(complete("(x + 1)^2 (2 x - 1)"));
        assert!(complete("x^2 (x - 1)"));
        assert!(!complete("(x^2 + 1) (x - 3)"));
        assert!(!complete("x^2 - 2"));
    }

    #[test]
    fn a_repeated_root_gives_one_solution_per_power_below_its_multiplicity() {
        let solutions = operator::<D>("x^3 - 3 x^2 + 3 x - 1")
            .exponential_solutions()
            .unwrap();

        assert_eq!(
            solutions.basis,
            [0, 1, 2].map(|degree| ExponentialMonomial {
                degree,
                rate: rational("1")
            })
        );
    }

    #[test]
    fn the_fibonacci_recurrence_has_no_rational_exponential_solution() {
        let solutions = operator::<S>("x^2 - x - 1")
            .exponential_solutions()
            .unwrap();

        assert!(solutions.basis.is_empty());
        assert_eq!(solutions.dimension, 2);
    }

    #[test]
    fn a_root_zero_of_a_recurrence_leaves_the_basis_incomplete() {
        let solutions = operator::<S>("x^2 (x - 2)")
            .exponential_solutions()
            .unwrap();

        assert_eq!(
            solutions.basis,
            [ExponentialMonomial {
                degree: 0,
                rate: rational("2")
            }]
        );
        assert!(!solutions.is_complete());
    }

    #[test]
    fn an_operator_with_a_coefficient_that_varies_has_no_characteristic() {
        let euler = OrePolynomial::<D>::new(vec![function("0 - 1", "1"), function("x", "1")]);

        assert_eq!(euler.characteristic(), None);
        assert_eq!(euler.exponential_solutions(), None);
        assert_eq!(OrePolynomial::<D>::zero().exponential_solutions(), None);
    }
    /// `f(z)` by Horner's rule.
    fn value(f: &Univariate<Rationals>, z: &Algebraic) -> Algebraic {
        f.coefficients()
            .iter()
            .rev()
            .fold(Algebraic::zero(), |sum, c| {
                sum * z.clone() + Algebraic::from(c.clone())
            })
    }

    #[test]
    fn the_algebraic_solutions_of_a_differential_equation_are_a_complete_basis() {
        for src in [
            "x^2 + 1",
            "x^2 - 2",
            "(x^2 + 1)^2 (x - 3)",
            "x^3 - 2",
            "x^2 (x^2 + x + 1)",
        ] {
            let solutions = operator::<D>(src)
                .algebraic_exponential_solutions()
                .unwrap();
            assert!(solutions.is_complete(), "{src}");
            // NOTE: `x^j e^{r x}` is a solution exactly when the
            // derivatives of the characteristic polynomial up to the
            // order `j` vanish at `r`.
            for monomial in &solutions.basis {
                let derived = (0..monomial.degree).fold(over_q(src), |f, _| f.derive());
                assert_eq!(value(&derived, &monomial.rate), Algebraic::zero(), "{src}");
            }
        }
    }

    #[test]
    fn the_harmonic_oscillator_has_the_rates_plus_and_minus_i() {
        let solutions = operator::<D>("x^2 + 1")
            .algebraic_exponential_solutions()
            .unwrap();
        let rates: Vec<Algebraic> = solutions.basis.into_iter().map(|m| m.rate).collect();
        assert_eq!(rates, [-Algebraic::i(), Algebraic::i()]);
    }

    #[test]
    fn the_fibonacci_recurrence_has_the_golden_ratio_and_its_conjugate_as_rates() {
        let solutions = operator::<S>("x^2 - x - 1")
            .algebraic_exponential_solutions()
            .unwrap();
        assert!(solutions.is_complete());
        let [small, golden] = solutions.basis.as_slice() else {
            panic!("two rates");
        };
        assert!(small.rate.is_real() && golden.rate.is_real());
        assert_eq!(small.rate.clone() + golden.rate.clone(), Algebraic::one());
        assert_eq!(small.rate.clone() * golden.rate.clone(), -Algebraic::one());
    }

    #[test]
    fn a_root_zero_leaves_the_algebraic_solutions_of_a_recurrence_incomplete() {
        let solutions = operator::<S>("x * (x^2 + 1)")
            .algebraic_exponential_solutions()
            .unwrap();
        assert_eq!(solutions.basis.len(), 2);
        assert!(!solutions.is_complete());
    }

    /// Euler-Cauchy operators, by their coefficients from the lowest.
    fn euler_cauchy_operators() -> Vec<OrePolynomial<D>> {
        [
            vec![("0 - 2", "1"), ("0", "1"), ("x^2", "1")],
            vec![("1", "1"), ("x", "1"), ("x^2", "1")],
            vec![("0 - 1", "x^2"), ("1", "x"), ("1", "1")],
            vec![("4", "1"), ("0 - 3 x", "1"), ("x^2", "1")],
            vec![("0", "1"), ("x^2", "1"), ("3 x^3", "1"), ("x^4", "1")],
            vec![("0", "1"), ("0", "1"), ("1", "2")],
        ]
        .into_iter()
        .map(|coefficients| {
            let coefficients = coefficients.into_iter();
            OrePolynomial::new(coefficients.map(|(n, d)| function(n, d)).collect())
        })
        .collect()
    }

    #[test]
    fn an_euler_cauchy_operator_is_a_power_of_x_times_its_form_in_x_times_the_derivative() {
        let theta = OrePolynomial::<D>::coefficient(function("x", "1"))
            * OrePolynomial::<D>::indeterminate();
        for operator in euler_cauchy_operators() {
            let (weight, form) = operator.euler_cauchy_form().unwrap();
            assert!(form.characteristic().is_some(), "{operator:?}");
            let mut power = OrePolynomial::<D>::one();
            let mut rebuilt = OrePolynomial::<D>::zero();
            for c in form.coefficients() {
                rebuilt = rebuilt + OrePolynomial::coefficient(c.clone()) * power.clone();
                power = theta.clone() * power;
            }
            let scale = match weight {
                0.. => (0..weight).fold(function("1", "1"), |p, _| {
                    Functions::<Rationals>::multiply(p, function("x", "1"))
                }),
                _ => (weight..0).fold(function("1", "1"), |p, _| {
                    Functions::<Rationals>::multiply(p, function("1", "x"))
                }),
            };
            assert_eq!(OrePolynomial::coefficient(scale) * rebuilt, operator);
        }
    }

    #[test]
    fn a_power_of_x_with_a_root_of_the_euler_cauchy_form_as_exponent_is_annihilated() {
        for operator in euler_cauchy_operators() {
            let (_, form) = operator.euler_cauchy_form().unwrap();
            for solution in form.exponential_solutions().unwrap().basis {
                // NOTE: the powers with a logarithm are no rational
                // functions.
                let exponent: Vec<usize> = (0..6)
                    .filter(|&n| Rationals::from_usize(n) == solution.rate)
                    .collect();
                if let ([exponent], 0) = (exponent.as_slice(), solution.degree) {
                    let power = (0..*exponent).fold(function("1", "1"), |p, _| {
                        Functions::<Rationals>::multiply(p, function("x", "1"))
                    });
                    assert_eq!(operator.apply(power), function("0", "1"), "{operator:?}");
                }
            }
        }
    }

    #[test]
    fn euler_cauchy_solutions_print_as_powers_and_logarithms() {
        let printed = |index: usize| {
            let (_, form) = euler_cauchy_operators()[index].euler_cauchy_form().unwrap();
            form.exponential_solutions()
                .unwrap()
                .powers("x")
                .to_string()
        };
        assert_eq!(printed(0), "{x^2, x^(-1)}");
        assert_eq!(printed(1), "{...}");
        assert_eq!(printed(2), "{x, x^(-1)}");
        assert_eq!(printed(3), "{x^2, x^2*log(x)}");
        assert_eq!(printed(4), "{1, log(x), log(x)^2}");
        assert_eq!(printed(5), "{1, x}");
        let (_, oscillating) = euler_cauchy_operators()[1].euler_cauchy_form().unwrap();
        assert_eq!(
            oscillating
                .algebraic_exponential_solutions()
                .unwrap()
                .powers("x")
                .to_string(),
            "{x^(-i), x^i}"
        );
    }

    #[test]
    fn the_weight_of_an_euler_cauchy_operator_is_the_common_excess_of_its_exponents() {
        let weights: Vec<isize> = euler_cauchy_operators()
            .iter()
            .map(|operator| operator.euler_cauchy_form().unwrap().0)
            .collect();
        assert_eq!(weights, [0, 0, -2, 0, 1, -2]);
    }

    #[test]
    fn an_operator_whose_exponents_do_not_follow_the_orders_has_no_euler_cauchy_form() {
        let harmonic = operator::<D>("x^2 + 1");
        let shifted = OrePolynomial::<D>::new(vec![function("1", "1"), function("x + 1", "1")]);
        let mixed = OrePolynomial::<D>::new(vec![function("1", "1"), function("x^2", "1")]);

        assert_eq!(harmonic.euler_cauchy_form(), None);
        assert_eq!(shifted.euler_cauchy_form(), None);
        assert_eq!(mixed.euler_cauchy_form(), None);
        assert_eq!(OrePolynomial::<D>::zero().euler_cauchy_form(), None);
    }

    #[test]
    fn an_operator_with_a_nonconstant_coefficient_has_no_algebraic_characteristic_roots() {
        let operator: OrePolynomial<D> =
            OrePolynomial::new(vec![function("x", "1"), function("1", "1")]);
        assert_eq!(operator.algebraic_exponential_solutions(), None);
    }
}
