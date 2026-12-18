//! Polynomial solutions of linear differential and recurrence equations
//! with polynomial coefficients over the rationals: a degree bound from
//! the indicial polynomial at infinity, then linear algebra on the
//! coefficients.

use eqn_algebra::field::fraction::{Frac, Fraction, FractionField};
use eqn_algebra::matrix::Matrix;
use eqn_algebra::number::{Q, QAdd, QMul};
use eqn_algebra::ring::domain::{GcdDomain, UniqueFactorizationDomain};
use eqn_algebra::ring::{Ring, SemiRing};
use eqn_core::quotient::Quotient;

use crate::ore::{Differentiation, OrePolynomial, Shift, SkewDerivation};
use crate::univariate::{Univariate, UnivariateRing};

type Rationals = (QAdd, QMul);
type Polynomials = UnivariateRing<Rationals>;
type Functions = FractionField<Polynomials>;

impl<S: SkewDerivation<Coefficients = Functions>> OrePolynomial<S> {
    /// The polynomial `p` as a coefficient.
    pub(crate) fn integral(p: Univariate<Rationals>) -> Frac<Polynomials> {
        Quotient::new(Fraction::integral(p))
    }

    /// The coefficients of a left multiple of `self` by a nonzero
    /// polynomial, chosen so that all of them are polynomials. The
    /// multiple has the same solutions.
    pub(crate) fn cleared(&self) -> Vec<Univariate<Rationals>> {
        let denominators = self
            .coefficients()
            .iter()
            .fold(Univariate::one(), |multiple, a| {
                let denominator = a.clone().into_representative().denominator().clone();
                let common = Polynomials::gcd(multiple.clone(), denominator.clone());
                multiple * Polynomials::divide_exactly(denominator, &common)
            });
        self.coefficients()
            .iter()
            .map(|a| {
                Functions::multiply(a.clone(), Self::integral(denominators.clone()))
                    .into_representative()
                    .numerator()
                    .clone()
            })
            .collect()
    }

    /// The largest degree a polynomial solution can have, or `None` when
    /// zero is the only one. `coefficients` are the `b_j` of the operator
    /// written as `\sum_j b_j \theta^j`, not all zero, where `\theta`
    /// lowers degrees by one with `\theta^j x^d = d (d - 1) \cdots
    /// (d - j + 1) x^{d - j} + \ldots`.
    ///
    /// With `b = \max_j (\deg b_j - j)`, the coefficient of `x^{d + b}` in
    /// the image of `x^d` is the indicial polynomial
    /// `\sum_{\deg b_j - j = b} \mathrm{lc}(b_j) d (d - 1) \cdots (d - j + 1)`
    /// at `d`, so the degree of a solution is a root of it.
    fn degree_bound(coefficients: &[Univariate<Rationals>]) -> Option<usize> {
        let excess =
            |(j, b): (usize, &Univariate<Rationals>)| Some(b.degree()? as isize - j as isize);
        let greatest = coefficients.iter().enumerate().filter_map(excess).max()?;
        let indicial = coefficients
            .iter()
            .enumerate()
            .filter(|&term| excess(term) == Some(greatest))
            .fold(Univariate::zero(), |indicial, (j, b)| {
                let lead =
                    Univariate::constant(b.leading().expect("a nonzero coefficient").clone());
                let falling = (0..j).fold(Univariate::one(), |falling, i| {
                    falling * (Univariate::x() - Univariate::constant(Rationals::from_usize(i)))
                });
                indicial + lead * falling
            });
        Polynomials::factor(indicial)
            .factors
            .into_iter()
            .filter_map(|(factor, _)| match factor.coefficients() {
                // NOTE: the factor is `d + c` with the root `-c`.
                [c, _] => Self::natural(&Rationals::negate(c.clone())),
                _ => None,
            })
            .max()
    }

    /// The natural number that `q` is, if it is one.
    fn natural(q: &Q) -> Option<usize> {
        let fraction = q.clone().into_representative();
        (*fraction.denominator() == eqn_core::set::Z::from(1))
            .then(|| usize::try_from(fraction.numerator()).ok())
            .flatten()
    }

    /// A basis of the polynomials of degree at most `bound` that the
    /// operator with the polynomial coefficients `cleared` annihilates.
    fn polynomial_kernel(
        cleared: Vec<Univariate<Rationals>>,
        bound: usize,
    ) -> Vec<Univariate<Rationals>> {
        let operator = Self::new(cleared.into_iter().map(Self::integral).collect());
        let images: Vec<Vec<Q>> = (0..=bound)
            .map(|k| {
                let power = (0..k).fold(Univariate::one(), |p, _| p * Univariate::x());
                operator
                    .apply(Self::integral(power))
                    .into_representative()
                    .numerator()
                    .coefficients()
                    .to_vec()
            })
            .collect();
        // NOTE: column `k` holds the image of `x^k`, so the kernel holds
        // the coefficients of the solutions.
        let rows = images.iter().map(Vec::len).max().unwrap_or(0).max(1);
        let mut matrix = Matrix::<Rationals>::zero(rows, bound + 1);
        for (k, image) in images.into_iter().enumerate() {
            for (row, coefficient) in image.into_iter().enumerate() {
                *matrix.entry_mut(row, k) = coefficient;
            }
        }
        matrix.kernel().into_iter().map(Univariate::new).collect()
    }
}

impl OrePolynomial<Differentiation<Functions>> {
    /// A basis of the polynomial solutions of `self \cdot y = 0`, for a
    /// nonzero operator; empty when zero is the only one. `None` for the
    /// zero operator, which every polynomial solves.
    pub fn polynomial_solutions(&self) -> Option<Vec<Univariate<Rationals>>> {
        self.order()?;
        let cleared = self.cleared();
        Some(match Self::degree_bound(&cleared) {
            Some(bound) => Self::polynomial_kernel(cleared, bound),
            None => Vec::new(),
        })
    }
}

impl OrePolynomial<Shift<Rationals>> {
    /// A basis of the polynomial solutions of the recurrence
    /// `self \cdot u = 0`, for a nonzero operator; empty when zero is the
    /// only one. `None` for the zero operator, which every polynomial
    /// solves.
    pub fn polynomial_solutions(&self) -> Option<Vec<Univariate<Rationals>>> {
        self.order()?;
        let cleared = self.cleared();
        // NOTE: in the difference `\Delta = S - 1`, which lowers degrees
        // by one, `\sum_i a_i S^i = \sum_j b_j \Delta^j` with
        // `b_j = \sum_i \binom{i}{j} a_i`. Row `i` of Pascal's triangle is
        // built from row `i - 1`.
        let mut binomials = vec![Rationals::one()];
        let mut differences = vec![Univariate::zero(); cleared.len()];
        for (i, a) in cleared.iter().enumerate() {
            for (j, binomial) in binomials.iter().enumerate() {
                differences[j] =
                    differences[j].clone() + Univariate::constant(binomial.clone()) * a.clone();
            }
            binomials = (0..=i + 1)
                .map(|j| {
                    let left = j
                        .checked_sub(1)
                        .map_or(Rationals::zero(), |j| binomials[j].clone());
                    let right = binomials.get(j).cloned().unwrap_or(Rationals::zero());
                    Rationals::add(left, right)
                })
                .collect();
        }
        Some(match Self::degree_bound(&differences) {
            Some(bound) => Self::polynomial_kernel(cleared, bound),
            None => Vec::new(),
        })
    }
}

#[cfg(test)]
mod tests {
    use eqn_algebra::field::Field;

    use super::*;
    use crate::Polynomial;

    type D = Differentiation<Functions>;
    type S = Shift<Rationals>;

    fn over_q(src: &str) -> Univariate<Rationals> {
        Univariate::try_from(src.parse::<Polynomial<Rationals>>().unwrap()).unwrap()
    }

    fn function(numerator: &str, denominator: &str) -> Frac<Polynomials> {
        Quotient::new(Fraction::new(over_q(numerator), over_q(denominator)))
    }

    /// The operator with polynomial coefficients, lowest first.
    fn operator<T>(coefficients: &[&str]) -> OrePolynomial<T>
    where
        T: SkewDerivation<Coefficients = Functions>,
    {
        OrePolynomial::new(coefficients.iter().map(|c| function(c, "1")).collect())
    }

    fn operators<T>() -> Vec<OrePolynomial<T>>
    where
        T: SkewDerivation<Coefficients = Functions>,
    {
        vec![
            operator(&["1"]),
            operator(&["0", "1"]),
            operator(&["0 - 1", "x"]),
            operator(&["1", "1"]),
            operator(&["x", "0", "x^2 + 1"]),
            OrePolynomial::new(vec![function("1", "x"), function("x", "x + 1")]),
        ]
    }

    /// The monic right factor of order one that annihilates the nonzero
    /// polynomial `p`.
    fn annihilator<T>(p: &Univariate<Rationals>) -> OrePolynomial<T>
    where
        T: SkewDerivation<Coefficients = Functions>,
    {
        let p = Quotient::new(Fraction::integral(p.clone()));
        let ratio = Functions::multiply(T::act(p.clone()), Functions::invert(p));
        OrePolynomial::new(vec![Functions::negate(ratio), Functions::one()])
    }

    fn assert_annihilated<T>(operator: &OrePolynomial<T>, solutions: &[Univariate<Rationals>])
    where
        T: SkewDerivation<Coefficients = Functions>,
    {
        for solution in solutions {
            assert!(!solution.is_zero());
            assert_eq!(
                operator.apply(Quotient::new(Fraction::integral(solution.clone()))),
                function("0", "1"),
                "{solution:?}"
            );
        }
    }

    fn planted() -> [Univariate<Rationals>; 4] {
        ["1", "x", "x^3 - 2 x + 5", "3 x^4 + x^2"].map(over_q)
    }

    #[test]
    fn every_polynomial_solution_of_a_differential_equation_is_annihilated() {
        for l in operators::<D>() {
            assert_annihilated(&l, &l.polynomial_solutions().unwrap());
        }
    }

    #[test]
    fn every_polynomial_solution_of_a_recurrence_is_annihilated() {
        for l in operators::<S>() {
            assert_annihilated(&l, &l.polynomial_solutions().unwrap());
        }
    }

    #[test]
    fn a_polynomial_solution_multiplied_in_is_found() {
        for p in planted() {
            for l in operators::<D>() {
                let product = l * annihilator::<D>(&p);
                let solutions = product.polynomial_solutions().unwrap();
                assert_annihilated(&product, &solutions);
                assert!(spans(&solutions, &p), "{p:?}");
            }
            for l in operators::<S>() {
                let product = l * annihilator::<S>(&p);
                let solutions = product.polynomial_solutions().unwrap();
                assert_annihilated(&product, &solutions);
                assert!(spans(&solutions, &p), "{p:?}");
            }
        }
    }

    /// Whether `p` is a combination of `basis`: adjoining it leaves the
    /// rank unchanged.
    fn spans(basis: &[Univariate<Rationals>], p: &Univariate<Rationals>) -> bool {
        let rank = |polynomials: Vec<&Univariate<Rationals>>| {
            let width = polynomials
                .iter()
                .map(|q| q.coefficients().len())
                .max()
                .unwrap_or(0);
            let mut matrix = Matrix::<Rationals>::zero(polynomials.len().max(1), width.max(1));
            for (row, q) in polynomials.iter().enumerate() {
                for (column, c) in q.coefficients().iter().enumerate() {
                    *matrix.entry_mut(row, column) = c.clone();
                }
            }
            matrix.reduce_rows().len()
        };
        rank(basis.iter().collect()) == rank(basis.iter().chain([p]).collect())
    }

    #[test]
    fn the_second_derivative_annihilates_the_polynomials_of_degree_below_two() {
        let solutions = operator::<D>(&["0", "0", "1"])
            .polynomial_solutions()
            .unwrap();

        assert_eq!(solutions, ["1", "x"].map(over_q));
    }

    #[test]
    fn the_legendre_equation_of_degree_two_has_the_legendre_polynomial() {
        // NOTE: `(1 - x^2) y'' - 2 x y' + 6 y = 0`.
        let solutions = operator::<D>(&["6", "0 - 2 x", "1 - x^2"])
            .polynomial_solutions()
            .unwrap();

        assert_eq!(solutions.len(), 1);
        assert!(spans(&solutions, &over_q("3 x^2 - 1")));
    }

    #[test]
    fn an_equation_with_exponential_solutions_has_no_polynomial_one() {
        assert_eq!(
            operator::<D>(&["0 - 1", "1"]).polynomial_solutions(),
            Some(Vec::new())
        );
        assert_eq!(
            operator::<S>(&["0 - 2", "1"]).polynomial_solutions(),
            Some(Vec::new())
        );
    }

    #[test]
    fn the_second_difference_annihilates_the_sequences_of_degree_below_two() {
        // NOTE: `u(n + 2) - 2 u(n + 1) + u(n) = 0`.
        let solutions = operator::<S>(&["1", "0 - 2", "1"])
            .polynomial_solutions()
            .unwrap();

        assert_eq!(solutions, ["1", "x"].map(over_q));
    }

    #[test]
    fn every_polynomial_solves_the_zero_operator() {
        assert_eq!(OrePolynomial::<D>::zero().polynomial_solutions(), None);
        assert_eq!(OrePolynomial::<S>::zero().polynomial_solutions(), None);
    }
}
