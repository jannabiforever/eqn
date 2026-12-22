//! Right-hand sides of linear equations with constant coefficients, and
//! initial values.
//!
//! # Mental model
//!
//! An exponential polynomial `\sum_r p_r(x) e^{r x}` is closed under the
//! operations an equation with constant coefficients performs: differentiating
//! one gives another, and so does shifting it. So if the right-hand side of
//! `L y = f` is of that form, a solution is too, and it can be found by
//! writing the answer with unknown coefficients and solving for them. The
//! only subtlety is resonance: when `e^{s x}` already solves the homogeneous
//! equation, the answer needs an extra factor `x^m`, with `m` the
//! multiplicity of `s` as a root of the characteristic polynomial.
//!
//! A particular solution plus the span of the homogeneous solutions is
//! every solution, and the initial values pick one out of it.
//!
//! # Why this shape
//!
//! The answer is a particular solution and a basis, kept as separate values,
//! and not one object that mixes them. The set of solutions of an
//! inhomogeneous equation is an affine space, not a vector space, so no
//! single basis describes it, and a type that pretended otherwise would
//! have wrong sums and scalar multiples.
//!
//! Initial values are an interface onto the basis, which is why they are
//! methods of the homogeneous solutions: they ask for a combination of the
//! basis that takes the given values, and say so by `None` when the basis
//! is not complete or no combination does.
//!
//! # Examples
//!
//! `y'' - 3 y' + 2 y = e^{3 x}` has the particular solution
//! `e^{3 x} / 2`, and with `y(0) = 0` and `y'(0) = 1` the solution
//! `(e^{3 x} - e^x) / 2`:
//!
//! ```
//! use eqn_algebra::field::fraction::Fraction;
//! use eqn_algebra::number::{Q, QAdd, QMul};
//! use eqn_core::quotient::Quotient;
//! use eqn_core::set::Z;
//!
//! type Rationals = (QAdd, QMul);
//!
//! fn q(n: i64) -> Q {
//!     Quotient::new(Fraction::integral(Z::from(n)))
//! }
//! use eqn_algebra::field::fraction::FractionField;
//! use eqn_poly::Polynomial;
//! use eqn_poly::constant_coefficients::inhomogeneous::ExponentialPolynomial;
//! use eqn_poly::ore::{Differentiation, OrePolynomial};
//! use eqn_poly::univariate::{Univariate, UnivariateRing};
//!
//! type D = Differentiation<FractionField<UnivariateRing<Rationals>>>;
//!
//! let characteristic = "x^2 - 3 x + 2".parse::<Polynomial<Rationals>>().unwrap();
//! let operator = OrePolynomial::<D>::new(
//!     Univariate::try_from(characteristic)
//!         .unwrap()
//!         .into_coefficients()
//!         .into_iter()
//!         .map(|c| Quotient::new(Fraction::integral(Univariate::constant(c))))
//!         .collect(),
//! );
//!
//! let right_hand_side = ExponentialPolynomial::term(q(3), Univariate::one());
//! let particular = operator.particular_solution(&right_hand_side).unwrap();
//! assert_eq!(particular.function("x").to_string(), "1/2*exp(3*x)");
//!
//! let basis = operator.exponential_solutions().unwrap();
//! let solution = basis
//!     .function_with_initial_values(&particular, &[q(0), q(1)])
//!     .unwrap();
//! assert_eq!(
//!     solution.function("x").to_string(),
//!     "1/2*exp(3*x) - 1/2*exp(x)"
//! );
//! ```
//!
//! # See also
//!
//! - [`super`]: the homogeneous equation, whose basis the initial values
//!   combine.
//! - [`crate::ore`]: the operators that act on exponential polynomials.
//! - [`super::system`]: first-order systems, which have no right-hand side
//!   here.

use std::fmt;
use std::ops::{Add, Neg};

use eqn_algebra::field::Field;
use eqn_algebra::matrix::Matrix;
use eqn_algebra::ring::RingElem;

use super::{ExponentialMonomial, ExponentialSolutions, Functions};
use crate::ore::{Differentiation, OrePolynomial, Shift, SkewDerivation};
use crate::univariate::Univariate;

// ================================================================================
// Exponential polynomials
// ================================================================================

/// An exponential polynomial over a field `F`: a finite sum
/// `\sum_r p_r(x) e^{r x}` with distinct rates `r` in `F` and nonzero
/// `p_r` in `F[x]`. Read as a sequence it is `\sum_r p_r(k) r^k`, with
/// `0^0 = 1`.
///
/// In characteristic zero the functions `x^j e^{r x}` are linearly
/// independent, and so are the sequences `k^j r^k` with `r \ne 0`, so a
/// sum is zero exactly when it has no term.
#[derive_where::derive_where(Clone, Debug; RingElem<F>)]
pub struct ExponentialPolynomial<F: Field> {
    terms: Vec<(RingElem<F>, Univariate<F>)>,
}

/// Collects the terms of like rates and drops the zero ones.
impl<F: Field> FromIterator<(RingElem<F>, Univariate<F>)> for ExponentialPolynomial<F> {
    fn from_iter<I: IntoIterator<Item = (RingElem<F>, Univariate<F>)>>(iter: I) -> Self {
        let mut terms: Vec<(RingElem<F>, Univariate<F>)> = Vec::new();
        for (rate, polynomial) in iter {
            match terms.iter_mut().find(|(r, _)| *r == rate) {
                Some((_, p)) => *p = std::mem::take(p) + polynomial,
                None => terms.push((rate, polynomial)),
            }
        }
        terms.retain(|(_, p)| !p.is_zero());
        Self { terms }
    }
}

impl<F: Field> From<ExponentialMonomial<F>> for ExponentialPolynomial<F> {
    fn from(monomial: ExponentialMonomial<F>) -> Self {
        let power = (0..monomial.degree).fold(Univariate::one(), |p, _| p * Univariate::x());
        Self::term(monomial.rate, power)
    }
}

impl<F: Field> ExponentialPolynomial<F> {
    /// The empty sum.
    pub fn zero() -> Self {
        Self { terms: Vec::new() }
    }

    /// `p(x) e^{r x}` for the rate `r` and the polynomial `p`.
    pub fn term(rate: RingElem<F>, polynomial: Univariate<F>) -> Self {
        [(rate, polynomial)].into_iter().collect()
    }

    /// The rates with their polynomials.
    pub fn terms(&self) -> &[(RingElem<F>, Univariate<F>)] {
        &self.terms
    }

    /// Whether this is the empty sum.
    pub fn is_zero(&self) -> bool {
        self.terms.is_empty()
    }

    /// The polynomial `p_r` of the rate `r`, which is zero for a rate
    /// that does not occur.
    pub fn polynomial_at(&self, rate: &RingElem<F>) -> Univariate<F> {
        let term = self.terms.iter().find(|(r, _)| r == rate);
        term.map_or_else(Univariate::zero, |(_, p)| p.clone())
    }

    /// `c` times the sum.
    pub fn scaled(self, c: &RingElem<F>) -> Self {
        let scalar = Univariate::constant(c.clone());
        let terms = self.terms.into_iter();
        terms.map(|(r, p)| (r, scalar.clone() * p)).collect()
    }

    /// The derivative of the function: `(p' + r p) e^{r x}` for each term.
    pub fn derivative(self) -> Self {
        let terms = self.terms.into_iter();
        terms
            .map(|(r, p)| {
                let scaled = Univariate::constant(r.clone()) * p.clone();
                (r, p.derive() + scaled)
            })
            .collect()
    }

    /// The shift `u(k + 1)` of the sequence `u(k)`: `r p(k + 1) r^k` for
    /// each term.
    pub fn shifted(self) -> Self {
        let step = Univariate::x() + Univariate::one();
        let terms = self.terms.into_iter();
        terms
            .map(|(r, p)| {
                let advanced = Univariate::constant(r.clone()) * p.composed(&step);
                (r, advanced)
            })
            .collect()
    }

    /// The value at zero, of the function and of the sequence alike:
    /// `\sum_r p_r(0)`.
    pub fn at_zero(&self) -> RingElem<F> {
        let constants = self.terms.iter().map(|(_, p)| p.eval(F::zero()));
        constants.fold(F::zero(), F::add)
    }

    /// The exponential monomials with their coefficients.
    fn monomials(&self) -> impl Iterator<Item = (RingElem<F>, ExponentialMonomial<F>)> + '_ {
        self.terms.iter().flat_map(|(rate, p)| {
            let coefficients = p.coefficients().iter().enumerate();
            coefficients
                .filter(|(_, c)| **c != F::zero())
                .map(|(degree, c)| {
                    let rate = rate.clone();
                    (c.clone(), ExponentialMonomial { degree, rate })
                })
        })
    }

    /// The sum as a function of `variable`, written
    /// `1/2*exp(x) - x*exp(2*x)`.
    pub fn function<'a>(&'a self, variable: &'a str) -> FunctionReading<'a, F> {
        FunctionReading {
            sum: self,
            variable,
        }
    }

    /// The sum as a sequence in `index`, written `2^k - 1`.
    pub fn sequence<'a>(&'a self, index: &'a str) -> SequenceReading<'a, F> {
        SequenceReading { sum: self, index }
    }
}

impl<F: Field> Add for ExponentialPolynomial<F> {
    type Output = Self;

    fn add(self, other: Self) -> Self {
        self.terms.into_iter().chain(other.terms).collect()
    }
}

impl<F: Field> Neg for ExponentialPolynomial<F> {
    type Output = Self;

    fn neg(self) -> Self {
        let terms = self.terms.into_iter();
        Self {
            terms: terms.map(|(r, p)| (r, -p)).collect(),
        }
    }
}

/// An [`ExponentialPolynomial`] read as a function of a variable.
#[derive_where::derive_where(Clone, Debug; RingElem<F>)]
pub struct FunctionReading<'a, F: Field> {
    sum: &'a ExponentialPolynomial<F>,
    variable: &'a str,
}

/// An [`ExponentialPolynomial`] read as a sequence in an index.
#[derive_where::derive_where(Clone, Debug; RingElem<F>)]
pub struct SequenceReading<'a, F: Field> {
    sum: &'a ExponentialPolynomial<F>,
    index: &'a str,
}

impl<F: Field> fmt::Display for FunctionReading<'_, F>
where
    RingElem<F>: fmt::Display,
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let monomials = self.sum.monomials();
        f.write_str(&ExponentialMonomial::<F>::sum(
            monomials.map(|(c, m)| (c, m.function(self.variable))),
        ))
    }
}

impl<F: Field> fmt::Display for SequenceReading<'_, F>
where
    RingElem<F>: fmt::Display,
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let monomials = self.sum.monomials();
        f.write_str(&ExponentialMonomial::<F>::sum(
            monomials.map(|(c, m)| (c, m.sequence(self.index))),
        ))
    }
}

// ================================================================================
// Undetermined coefficients
// ================================================================================

impl<F: Field> ExponentialPolynomial<F> {
    /// `0!, 1!, ..., (count - 1)!` in `F`.
    fn factorials(count: usize) -> Vec<RingElem<F>> {
        let mut factorials = Vec::with_capacity(count);
        let mut factorial = F::one();
        for n in 0..count {
            if n > 0 {
                factorial = F::multiply(factorial, F::from_usize(n));
            }
            factorials.push(factorial.clone());
        }
        factorials
    }

    /// The inverses of `0!, 1!, ..., (count - 1)!`, or `None` when one of
    /// them is zero in `F`.
    fn inverse_factorials(count: usize) -> Option<Vec<RingElem<F>>> {
        let factorials = Self::factorials(count).into_iter();
        factorials
            .map(|n| (n != F::zero()).then(|| F::invert(n)))
            .collect()
    }

    /// For a basis `e_0, e_1, ...` that an operator `\delta` lowers,
    /// `\delta e_n = e_{n - 1}` and `\delta e_0 = 0`, and a nonzero
    /// `c(\delta) = \sum_j c_j \delta^j`: the coordinates of the `q` with
    /// `c(\delta) q = p` that has no component along `e_n` for `n` below
    /// the order of vanishing of `c`, from the coordinates of `p`.
    fn preimage(c: &[RingElem<F>], p: &[RingElem<F>]) -> Vec<RingElem<F>> {
        let order = c.iter().position(|c| *c != F::zero()).expect("nonzero");
        let lead = F::invert(c[order].clone());
        let mut q = vec![F::zero(); order + p.len()];
        for n in (0..p.len()).rev() {
            // NOTE: the component of `c(\delta) q` along `e_n` is
            // `\sum_j c_{order + j} q_{order + n + j}`.
            let later = (1..p.len() - n).take_while(|j| order + j < c.len());
            let known = later.fold(F::zero(), |sum, j| {
                let product = F::multiply(c[order + j].clone(), q[order + n + j].clone());
                F::add(sum, product)
            });
            let rest = F::add(p[n].clone(), F::negate(known));
            q[order + n] = F::multiply(rest, lead.clone());
        }
        q
    }

    /// The `q` with `c(\partial) q = p` for the derivative `\partial` of
    /// `F[x]`, which lowers the divided powers `x^n / n!`. `None` when a
    /// factorial that the divided powers need is zero in `F`.
    fn differential_preimage(c: &Univariate<F>, p: &Univariate<F>) -> Option<Univariate<F>> {
        let factorials = Self::factorials(p.coefficients().len());
        let coordinates: Vec<_> = p.coefficients().iter().cloned().zip(factorials).collect();
        let coordinates: Vec<_> = coordinates
            .into_iter()
            .map(|(a, n)| F::multiply(a, n))
            .collect();
        let q = Self::preimage(c.coefficients(), &coordinates);
        let inverses = Self::inverse_factorials(q.len())?;
        let coefficients = q.into_iter().zip(inverses);
        Some(Univariate::new(
            coefficients.map(|(a, n)| F::multiply(a, n)).collect(),
        ))
    }

    /// The `q` with `c(\Delta) q = p` for the difference
    /// `\Delta q = q(k + 1) - q(k)` of `F[k]`, which lowers the binomial
    /// coefficients `\binom{k}{n}`. `None` when a factorial that the
    /// binomial coefficients need is zero in `F`.
    fn difference_preimage(c: &Univariate<F>, p: &Univariate<F>) -> Option<Univariate<F>> {
        let step = Univariate::x() + Univariate::one();
        // NOTE: the coordinate of `p` along `\binom{k}{n}` is
        // `(\Delta^n p)(0)`.
        let mut coordinates = Vec::with_capacity(p.coefficients().len());
        let mut difference = p.clone();
        while !difference.is_zero() {
            coordinates.push(difference.eval(F::zero()));
            difference = difference.composed(&step) - difference;
        }
        let q = Self::preimage(c.coefficients(), &coordinates);
        let inverses = Self::inverse_factorials(q.len())?;
        // NOTE: `\binom{k}{n} = k (k - 1) \cdots (k - n + 1) / n!`.
        let mut falling = Univariate::<F>::one();
        let mut sum = Univariate::<F>::zero();
        for (n, (a, inverse)) in q.into_iter().zip(inverses).enumerate() {
            sum = sum + Univariate::constant(F::multiply(a, inverse)) * falling.clone();
            falling = falling * (Univariate::x() - Univariate::constant(F::from_usize(n)));
        }
        Some(sum)
    }
}

impl<F: Field> OrePolynomial<Differentiation<Functions<F>>>
where
    Differentiation<Functions<F>>: SkewDerivation<Coefficients = Functions<F>>,
{
    /// A solution of `self \cdot y = f` for a nonzero operator with
    /// constant coefficients and an exponential polynomial `f`, by
    /// undetermined coefficients: for each term `p(x) e^{s x}` of `f` a
    /// term `x^m q(x) e^{s x}`, with `q` of the degree of `p` and `m` the
    /// multiplicity of `s` as a root of the characteristic polynomial.
    ///
    /// `None` when the operator is zero, when a coefficient is not a
    /// constant, and when an integer that the method divides by is zero
    /// in `F`.
    pub fn particular_solution(
        &self,
        f: &ExponentialPolynomial<F>,
    ) -> Option<ExponentialPolynomial<F>> {
        let characteristic = self.characteristic().filter(|c| !c.is_zero())?;
        let terms = f.terms().iter().map(|(s, p)| {
            // NOTE: `L (q e^{s x}) = e^{s x} \chi(\partial + s) q`.
            let shift = Univariate::x() + Univariate::constant(s.clone());
            let twisted = characteristic.composed(&shift);
            let q = ExponentialPolynomial::differential_preimage(&twisted, p)?;
            Some((s.clone(), q))
        });
        terms.collect()
    }
}

impl<F: Field> OrePolynomial<Shift<F>> {
    /// A solution of the recurrence `self \cdot u = f` for a nonzero
    /// operator with constant coefficients and an exponential polynomial
    /// `f` with nonzero rates, read as a sequence, by undetermined
    /// coefficients: for each term `p(k) s^k` of `f` a term
    /// `q(k) s^k`, with `q` of the degree of `p` plus the multiplicity of
    /// `s` as a root of the characteristic polynomial.
    ///
    /// `None` when the operator is zero, when a coefficient is not a
    /// constant, when a rate of `f` is zero, and when an integer that the
    /// method divides by is zero in `F`.
    pub fn particular_solution(
        &self,
        f: &ExponentialPolynomial<F>,
    ) -> Option<ExponentialPolynomial<F>> {
        let characteristic = self.characteristic().filter(|c| !c.is_zero())?;
        let terms = f.terms().iter().map(|(s, p)| {
            if *s == F::zero() {
                return None;
            }
            // NOTE: `L (q(k) s^k) = s^k \chi(s (1 + \Delta)) q`.
            let scale = Univariate::new(vec![s.clone(), s.clone()]);
            let twisted = characteristic.composed(&scale);
            let q = ExponentialPolynomial::difference_preimage(&twisted, p)?;
            Some((s.clone(), q))
        });
        terms.collect()
    }
}

// ================================================================================
// Initial values
// ================================================================================

impl<F: Field> ExponentialSolutions<F> {
    /// The sum of `particular` and a combination of the basis whose
    /// images under the powers of `next`, from the power zero up, take
    /// `values` at zero.
    fn with_initial_values(
        &self,
        particular: &ExponentialPolynomial<F>,
        values: &[RingElem<F>],
        next: fn(ExponentialPolynomial<F>) -> ExponentialPolynomial<F>,
    ) -> Option<ExponentialPolynomial<F>> {
        if !self.is_complete() || values.len() != self.dimension {
            return None;
        }
        let basis: Vec<ExponentialPolynomial<F>> =
            self.basis.iter().cloned().map(Into::into).collect();
        let mut images = basis.clone();
        let mut offset = particular.clone();
        let mut rows = Vec::with_capacity(values.len());
        for value in values {
            let mut row: Vec<_> = images.iter().map(ExponentialPolynomial::at_zero).collect();
            row.push(F::add(value.clone(), F::negate(offset.at_zero())));
            rows.push(row);
            images = images.into_iter().map(next).collect();
            offset = next(offset);
        }
        let mut system = Matrix::<F>::from_rows(rows);
        if system.reduce_rows() != (0..self.dimension).collect::<Vec<_>>() {
            return None;
        }
        let combination = basis.into_iter().enumerate();
        Some(combination.fold(particular.clone(), |sum, (j, element)| {
            sum + element.scaled(system.entry(j, self.dimension))
        }))
    }

    /// For a complete basis of the solutions of a differential equation
    /// `L y = 0` of the order `n` and a solution `particular` of
    /// `L y = f`: the solution `y` of `L y = f` with
    /// `y^{(i)}(0) = values_i` for each `i` below `n`.
    ///
    /// The equation does not change under a translation of `x`, so the
    /// solution with these values at a point `x_0` is `y(x - x_0)`.
    ///
    /// `None` when the basis is not complete, when the number of values
    /// is not the order, and when no combination of the basis takes the
    /// values.
    pub fn function_with_initial_values(
        &self,
        particular: &ExponentialPolynomial<F>,
        values: &[RingElem<F>],
    ) -> Option<ExponentialPolynomial<F>> {
        self.with_initial_values(particular, values, ExponentialPolynomial::derivative)
    }

    /// For a complete basis of the solutions of a recurrence `L u = 0` of
    /// the order `n` and a solution `particular` of `L u = f`: the
    /// solution `u` of `L u = f` with `u(i) = values_i` for each `i`
    /// below `n`.
    ///
    /// `None` when the basis is not complete, when the number of values
    /// is not the order, and when no combination of the basis takes the
    /// values.
    pub fn sequence_with_initial_values(
        &self,
        particular: &ExponentialPolynomial<F>,
        values: &[RingElem<F>],
    ) -> Option<ExponentialPolynomial<F>> {
        self.with_initial_values(particular, values, ExponentialPolynomial::shifted)
    }
}

#[cfg(test)]
mod tests {
    use eqn_algebra::field::fraction::{Frac, Fraction};
    use eqn_algebra::field::{Fp, PrimeField};
    use eqn_algebra::number::{Q, QAdd, QMul};
    use eqn_algebra::ring::{Ring, SemiRing};
    use eqn_core::quotient::Quotient;
    use eqn_core::set::Z;

    use super::*;
    use crate::Polynomial;
    use crate::algebraic::{Algebraic, AlgebraicNumbers};
    use crate::univariate::UnivariateRing;

    type Rationals = (QAdd, QMul);
    type Function = Frac<UnivariateRing<Rationals>>;
    type D = Differentiation<Functions<Rationals>>;
    type S = Shift<Rationals>;
    type Sum = ExponentialPolynomial<Rationals>;

    fn over_q(src: &str) -> Univariate<Rationals> {
        Univariate::try_from(src.parse::<Polynomial<Rationals>>().unwrap()).unwrap()
    }

    fn rational(numerator: i64, denominator: i64) -> Q {
        Quotient::new(Fraction::new(Z::from(numerator), Z::from(denominator)))
    }

    fn constant(c: Q) -> Function {
        Quotient::new(Fraction::integral(Univariate::constant(c)))
    }

    /// The operator with the characteristic polynomial `src`.
    fn operator<T>(src: &str) -> OrePolynomial<T>
    where
        T: SkewDerivation<Coefficients = Functions<Rationals>>,
    {
        let coefficients = over_q(src).into_coefficients().into_iter();
        OrePolynomial::new(coefficients.map(constant).collect())
    }

    /// `\sum p(x) e^{r x}` over the pairs `(r, p)`.
    fn sum(terms: &[(i64, &str)]) -> Sum {
        let terms = terms.iter();
        terms.map(|(r, p)| (rational(*r, 1), over_q(p))).collect()
    }

    fn characteristics() -> [&'static str; 7] {
        [
            "x - 2",
            "x^2 - 3 x + 2",
            "x^3 - 3 x^2 + 3 x - 1",
            "(x + 1)^2 (2 x - 1)",
            "x^2 (x - 1)",
            "(x^2 + 1) (x - 3)",
            "x^2 - x - 1",
        ]
    }

    fn right_hand_sides() -> Vec<Sum> {
        vec![
            sum(&[]),
            sum(&[(0, "1")]),
            sum(&[(0, "x^3 - 2 x")]),
            sum(&[(1, "1")]),
            sum(&[(2, "x^2 + 1"), (-1, "3 x")]),
            sum(&[(1, "x"), (0, "x^2"), (3, "5")]),
        ]
    }

    /// `\sum_i a_i next^i(y)` for the coefficients `a_i` of the
    /// characteristic polynomial `src`.
    fn image(src: &str, y: &Sum, next: fn(Sum) -> Sum) -> Sum {
        let mut power = y.clone();
        let mut image = Sum::zero();
        for a in over_q(src).into_coefficients() {
            image = image + power.clone().scaled(&a);
            power = next(power);
        }
        image
    }

    /// The first `count` terms of the sequence.
    fn sequence_terms(u: &Sum, count: usize) -> Vec<Q> {
        let mut shifted = u.clone();
        let mut terms = Vec::with_capacity(count);
        for _ in 0..count {
            terms.push(shifted.at_zero());
            shifted = shifted.shifted();
        }
        terms
    }

    #[test]
    fn sums_of_exponential_polynomials_collect_like_rates_and_drop_zero_terms() {
        let a = sum(&[(1, "x"), (2, "3")]);
        let b = sum(&[(2, "0 - 3"), (1, "1")]);
        let total = a.clone() + b;

        assert_eq!(total.terms(), [(rational(1, 1), over_q("x + 1"))]);
        assert_eq!(total.polynomial_at(&rational(2, 1)), Univariate::zero());
        assert!((a.clone() + -a).is_zero());
    }

    #[test]
    fn the_derivative_satisfies_the_product_rule_on_each_term() {
        let y = sum(&[(2, "x^2"), (0, "x")]);
        let expected = sum(&[(2, "2 x^2 + 2 x"), (0, "1")]);

        assert!((y.derivative() + -expected).is_zero());
    }

    #[test]
    fn the_shift_of_a_sequence_moves_its_terms_down_by_one() {
        let u = sum(&[(2, "x^2 + 1"), (1, "x"), (-3, "2")]);
        let terms = sequence_terms(&u, 6);
        let shifted = sequence_terms(&u.shifted(), 5);

        assert_eq!(terms[1..], shifted);
        // NOTE: `u(1) = 2 \cdot 2 + 1 - 6` and `u(2) = 5 \cdot 4 + 2 + 18`.
        assert_eq!(terms[..3], [3, -1, 40].map(|n| rational(n, 1)));
    }

    #[test]
    fn a_particular_solution_of_a_differential_equation_satisfies_it() {
        for src in characteristics() {
            for f in right_hand_sides() {
                let y = operator::<D>(src).particular_solution(&f).unwrap();
                let residue = image(src, &y, Sum::derivative) + -f.clone();
                assert!(residue.is_zero(), "{src}: {f:?}");
            }
        }
    }

    #[test]
    fn a_particular_solution_of_a_recurrence_satisfies_it() {
        let nonzero_rates = |f: &Sum| f.terms().iter().all(|(r, _)| *r != Rationals::zero());
        for src in characteristics() {
            for f in right_hand_sides().into_iter().filter(nonzero_rates) {
                let u = operator::<S>(src).particular_solution(&f).unwrap();
                let residue = image(src, &u, Sum::shifted) + -f.clone();
                assert!(residue.is_zero(), "{src}: {f:?}");
            }
        }
    }

    #[test]
    fn a_resonant_right_hand_side_raises_the_degree_by_the_multiplicity_of_its_rate() {
        let triple = operator::<D>("x^3 - 3 x^2 + 3 x - 1");
        let y = triple.particular_solution(&sum(&[(1, "6")])).unwrap();
        assert_eq!(y.terms(), [(rational(1, 1), over_q("x^3"))]);

        let double = operator::<S>("x^2 - 2 x + 1");
        let u = double.particular_solution(&sum(&[(1, "1")])).unwrap();
        // NOTE: `\binom{k}{2}`.
        let half = Univariate::constant(rational(1, 2));
        assert_eq!(u.terms(), [(rational(1, 1), half * over_q("x^2 - x"))]);
    }

    #[test]
    fn a_right_hand_side_with_the_rate_zero_has_no_particular_sequence() {
        let recurrence = operator::<S>("x - 2");

        assert!(recurrence.particular_solution(&sum(&[(0, "1")])).is_none());
    }

    #[test]
    fn an_operator_without_a_characteristic_polynomial_has_no_particular_solution() {
        let x = Quotient::new(Fraction::integral(Univariate::<Rationals>::x()));
        let varying = OrePolynomial::<D>::new(vec![constant(rational(1, 1)), x]);
        let f = sum(&[(0, "1")]);

        assert!(varying.particular_solution(&f).is_none());
        assert!(OrePolynomial::<D>::zero().particular_solution(&f).is_none());
        assert!(OrePolynomial::<S>::zero().particular_solution(&f).is_none());
    }

    #[test]
    fn a_factorial_that_vanishes_in_the_field_leaves_no_particular_solution() {
        type F5 = PrimeField<5>;
        let one = || Quotient::new(Fraction::integral(Univariate::<F5>::one()));
        let zero = || Quotient::new(Fraction::integral(Univariate::<F5>::zero()));
        let f = ExponentialPolynomial::<F5>::term(Fp::new(0), Univariate::one());
        let fourth = OrePolynomial::<Differentiation<Functions<F5>>>::new(vec![
            zero(),
            zero(),
            zero(),
            zero(),
            one(),
        ]);
        let fifth =
            OrePolynomial::<Differentiation<Functions<F5>>>::indeterminate() * fourth.clone();

        // NOTE: `(x^4 / 24)'''' = 1` and `24 = -1` modulo five.
        let y = fourth.particular_solution(&f).unwrap();
        let x_to_the_fourth = (0..4).fold(Univariate::<F5>::one(), |p, _| p * Univariate::x());
        assert_eq!(
            y.terms(),
            [(
                Fp::new(0),
                Univariate::constant(Fp::new(4)) * x_to_the_fourth
            )]
        );
        assert!(fifth.particular_solution(&f).is_none());
    }

    #[test]
    fn the_solution_with_initial_values_satisfies_the_equation_and_takes_the_values() {
        let values = [[0, 0, 0], [1, 0, 0], [2, -1, 3], [0, 5, -2]];
        for src in characteristics() {
            let operator = operator::<D>(src);
            let solutions = operator.exponential_solutions().unwrap();
            for f in right_hand_sides() {
                let particular = operator.particular_solution(&f).unwrap();
                for values in values {
                    let values: Vec<Q> = values[..solutions.dimension]
                        .iter()
                        .map(|&n| rational(n, 1))
                        .collect();
                    let y = solutions.function_with_initial_values(&particular, &values);
                    assert_eq!(y.is_some(), solutions.is_complete(), "{src}");
                    let Some(y) = y else { continue };
                    let residue = image(src, &y, Sum::derivative) + -f.clone();
                    assert!(residue.is_zero(), "{src}: {f:?}");
                    let mut derivative = y;
                    for value in values {
                        assert_eq!(derivative.at_zero(), value, "{src}: {f:?}");
                        derivative = derivative.derivative();
                    }
                }
            }
        }
    }

    #[test]
    fn the_sequence_with_initial_values_agrees_with_the_recurrence_run_forward() {
        // NOTE: each recurrence is monic, so it gives `u(k + n)` from the
        // `n` terms before it.
        let run = |src: &str, f: &Sum, mut terms: Vec<Q>| {
            let coefficients = over_q(src).into_coefficients();
            let order = coefficients.len() - 1;
            let forcing = sequence_terms(f, 8);
            for (k, forced) in forcing.into_iter().enumerate() {
                let known = (0..order).fold(Rationals::zero(), |sum, i| {
                    let product =
                        Rationals::multiply(coefficients[i].clone(), terms[k + i].clone());
                    Rationals::add(sum, product)
                });
                terms.push(Rationals::add(forced, Rationals::negate(known)));
            }
            terms
        };
        let forcings = [sum(&[]), sum(&[(1, "1")]), sum(&[(2, "x"), (1, "x^2")])];
        for src in [
            "x - 2",
            "x^2 - 3 x + 2",
            "x^2 - 2 x + 1",
            "(x + 1)^2 (x - 3)",
        ] {
            let operator = operator::<S>(src);
            let solutions = operator.exponential_solutions().unwrap();
            for f in &forcings {
                let particular = operator.particular_solution(f).unwrap();
                let values: Vec<Q> = [2, -1, 5][..solutions.dimension]
                    .iter()
                    .map(|&n| rational(n, 1))
                    .collect();
                let u = solutions
                    .sequence_with_initial_values(&particular, &values)
                    .unwrap();
                let expected = run(src, f, values);
                assert_eq!(sequence_terms(&u, expected.len()), expected, "{src}: {f:?}");
            }
        }
    }

    #[test]
    fn the_hyperbolic_cosine_solves_its_initial_value_problem() {
        let solutions = operator::<D>("x^2 - 1").exponential_solutions().unwrap();
        let values = [rational(1, 1), rational(0, 1)];
        let y = solutions
            .function_with_initial_values(&Sum::zero(), &values)
            .unwrap();
        let half = Univariate::constant(rational(1, 2));

        assert_eq!(y.polynomial_at(&rational(1, 1)), half);
        assert_eq!(y.polynomial_at(&rational(-1, 1)), half);
        assert_eq!(y.terms().len(), 2);
    }

    #[test]
    fn the_sine_solves_its_initial_value_problem_over_the_algebraic_numbers() {
        let solutions = operator::<D>("x^2 + 1")
            .algebraic_exponential_solutions()
            .unwrap();
        let values = [Algebraic::zero(), Algebraic::one()];
        let y = solutions
            .function_with_initial_values(&ExponentialPolynomial::zero(), &values)
            .unwrap();
        // NOTE: `\sin x = (e^{i x} - e^{-i x}) / (2 i)`.
        let half_i = Algebraic::from(rational(1, 2)) * Algebraic::i();

        assert_eq!(
            y.polynomial_at(&Algebraic::i()),
            Univariate::constant(-half_i.clone())
        );
        assert_eq!(
            y.polynomial_at(&-Algebraic::i()),
            Univariate::constant(half_i)
        );
    }

    #[test]
    fn the_fibonacci_numbers_are_the_sequence_with_the_initial_values_zero_and_one() {
        let solutions = operator::<S>("x^2 - x - 1")
            .algebraic_exponential_solutions()
            .unwrap();
        let values = [Algebraic::zero(), Algebraic::one()];
        let mut fibonacci = solutions
            .sequence_with_initial_values(&ExponentialPolynomial::zero(), &values)
            .unwrap();

        for expected in [0, 1, 1, 2, 3, 5, 8] {
            assert_eq!(fibonacci.at_zero(), Algebraic::from(rational(expected, 1)));
            fibonacci = fibonacci.shifted();
        }
    }

    #[test]
    fn an_incomplete_basis_or_a_wrong_number_of_values_gives_no_solution() {
        let incomplete = operator::<D>("x^2 + 1").exponential_solutions().unwrap();
        let complete = operator::<D>("x^2 - 1").exponential_solutions().unwrap();
        let values = [rational(1, 1), rational(0, 1)];

        assert!(
            incomplete
                .function_with_initial_values(&Sum::zero(), &values)
                .is_none()
        );
        assert!(
            complete
                .function_with_initial_values(&Sum::zero(), &values[..1])
                .is_none()
        );
    }

    #[test]
    fn exponential_polynomials_print_as_functions_and_as_sequences() {
        let operator = operator::<D>("x^2 - 3 x + 2");
        let particular = operator.particular_solution(&sum(&[(1, "1")])).unwrap();
        assert_eq!(particular.function("x").to_string(), "-x*exp(x)");
        let solutions = operator.exponential_solutions().unwrap();
        let y = solutions
            .function_with_initial_values(&particular, &[rational(0, 1), rational(1, 2)])
            .unwrap();
        assert_eq!(
            y.function("t").to_string(),
            "-3/2*exp(t) - t*exp(t) + 3/2*exp(2*t)"
        );
        assert_eq!(Sum::zero().function("x").to_string(), "0");
        assert_eq!(
            sum(&[(1, "x^2 - 1"), (2, "1")]).sequence("k").to_string(),
            "-1 + k^2 + 2^k"
        );
        let cosine = self::operator::<D>("x^2 + 1")
            .algebraic_exponential_solutions()
            .unwrap()
            .function_with_initial_values(
                &ExponentialPolynomial::<AlgebraicNumbers>::zero(),
                &[Algebraic::one(), Algebraic::zero()],
            )
            .unwrap();
        assert_eq!(
            cosine.function("x").to_string(),
            "1/2*exp(-i*x) + 1/2*exp(i*x)"
        );
    }
}
