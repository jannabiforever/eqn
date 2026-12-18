//! Linear differential and recurrence equations with constant
//! coefficients, solved from the roots of the characteristic polynomial.

use std::fmt;

use eqn_algebra::field::Field;
use eqn_algebra::field::fraction::{Frac, FractionField};
use eqn_algebra::number::{QAdd, QMul};
use eqn_algebra::ring::RingElem;
use eqn_algebra::ring::domain::UniqueFactorizationDomain;

use crate::algebraic::{Algebraic, AlgebraicNumbers};
use crate::factor::FactorableField;
use crate::ore::{Differentiation, OrePolynomial, Shift, SkewDerivation};
use crate::univariate::{Univariate, UnivariateRing};

/// The rational functions `F(x)`, the coefficients of the operators.
type Functions<F> = FractionField<UnivariateRing<F>>;

/// An exponential monomial with the rate `r` and the degree `j`: the
/// function `x^j e^{r x}` as a solution of a differential equation, and
/// the sequence `k^j r^k` as a solution of a recurrence.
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

impl<F: Field> ExponentialMonomial<F>
where
    RingElem<F>: fmt::Display,
{
    /// The power `variable^degree`, which is nothing for the degree zero.
    fn power(&self, variable: &str) -> Option<String> {
        match self.degree {
            0 => None,
            1 => Some(variable.to_owned()),
            j => Some(format!("{variable}^{j}")),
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
        let roots = UnivariateRing::<F>::factor(characteristic)
            .factors
            .into_iter()
            .filter_map(|(factor, multiplicity)| match factor.coefficients() {
                // NOTE: the irreducible factors are monic.
                [b, _] => Some((F::negate(b.clone()), multiplicity.get())),
                _ => None,
            })
            .collect();
        Some(roots)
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

    #[test]
    fn an_operator_with_a_nonconstant_coefficient_has_no_algebraic_characteristic_roots() {
        let operator: OrePolynomial<D> =
            OrePolynomial::new(vec![function("x", "1"), function("1", "1")]);
        assert_eq!(operator.algebraic_exponential_solutions(), None);
    }
}
