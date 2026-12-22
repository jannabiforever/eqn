//! Rational solutions of linear differential and recurrence equations
//! with polynomial coefficients over the rationals: a universal
//! denominator, a polynomial that the denominator of every rational
//! solution divides, then polynomial solutions for the numerators.
//!
//! # Mental model
//!
//! A rational solution `y = p / q` has poles, and the poles of a solution
//! of a linear equation cannot be anywhere: a pole can only sit where the
//! leading coefficient of the operator vanishes, and its order is bounded
//! by an indicial polynomial at that point. So there is a polynomial `q_0`,
//! the universal denominator, that is divisible by the denominator of
//! every rational solution. Substituting `y = p / q_0` turns the problem
//! into one about the polynomial `p`.
//!
//! For a recurrence, the universal denominator is built from the integer
//! translates of the roots of the extreme coefficients (Abramov's
//! algorithm).
//!
//! # Why this shape
//!
//! The reduction is to a problem that is already solved. Once the universal
//! denominator is known the rest is [`crate::polynomial_solutions`], so
//! this module is only the denominator and the substitution, and any
//! improvement to the polynomial solver improves this one too.
//!
//! The universal denominator is a bound and not a guess: a solution with a
//! denominator outside it does not exist, so the basis returned is of all
//! rational solutions.
//!
//! # Examples
//!
//! `x y' + y = 0` is solved by `1 / x`, and by no nonzero polynomial:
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
//! type Functions = FractionField<UnivariateRing<Rationals>>;
//! type D = Differentiation<Functions>;
//!
//! fn function(numerator: &str, denominator: &str) -> Frac<UnivariateRing<Rationals>> {
//!     let p =
//!         |s: &str| Univariate::try_from(s.parse::<Polynomial<Rationals>>().unwrap()).unwrap();
//!     Quotient::new(Fraction::new(p(numerator), p(denominator)))
//! }
//!
//! let zero = function("0", "1");
//!
//! // 1 + x D
//! let operator = OrePolynomial::<D>::new(vec![function("1", "1"), function("x", "1")]);
//!
//! assert!(operator.polynomial_solutions().unwrap().is_empty());
//!
//! let basis = operator.rational_solutions().unwrap();
//! assert_eq!(basis.len(), 1);
//! assert_eq!(operator.apply(basis[0].clone()), zero);
//! ```
//!
//! The universal denominator of that equation is `x` itself, the root of
//! the leading coefficient:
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
//! type Functions = FractionField<UnivariateRing<Rationals>>;
//! type D = Differentiation<Functions>;
//!
//! fn function(numerator: &str, denominator: &str) -> Frac<UnivariateRing<Rationals>> {
//!     let p =
//!         |s: &str| Univariate::try_from(s.parse::<Polynomial<Rationals>>().unwrap()).unwrap();
//!     Quotient::new(Fraction::new(p(numerator), p(denominator)))
//! }
//!
//! let zero = function("0", "1");
//!
//! let operator = OrePolynomial::<D>::new(vec![function("1", "1"), function("x", "1")]);
//! let denominator = operator.universal_denominator().unwrap();
//!
//! assert_eq!(denominator.degree(), Some(1));
//! ```
//!
//! # See also
//!
//! - [`crate::polynomial_solutions`]: the numerators.
//! - [`crate::ore`]: the operators, differential and recurrence.
//! - [`crate::kovacic`]: Liouvillian solutions of order two, which need not be
//!   rational.
//! - [`crate::factor`]: the factorization of the leading coefficient that
//!   locates the poles.

use std::collections::BTreeSet;

use eqn_algebra::field::Field;
use eqn_algebra::field::fraction::{Frac, FractionField};
use eqn_algebra::number::{Q, QAdd, QMul};
use eqn_algebra::ring::domain::{GcdDomain, UniqueFactorizationDomain};
use eqn_algebra::ring::{Ring, SemiRing};

use crate::ore::{Differentiation, OrePolynomial, Shift, SkewDerivation};
use crate::univariate::{Univariate, UnivariateRing};

type Rationals = (QAdd, QMul);
type Polynomials = UnivariateRing<Rationals>;
type Functions = FractionField<Polynomials>;

impl<S: SkewDerivation<Coefficients = Functions>> OrePolynomial<S> {
    /// The integer that `q` is, if it is one.
    fn integer(q: &Q) -> Option<isize> {
        let fraction = q.clone().into_representative();
        (*fraction.denominator() == eqn_core::set::Z::from(1))
            .then(|| isize::try_from(fraction.numerator()).ok())
            .flatten()
    }

    /// The integer `h` as a rational number.
    fn rational(h: isize) -> Q {
        let magnitude = Rationals::from_usize(h.unsigned_abs());
        match h < 0 {
            true => Rationals::negate(magnitude),
            false => magnitude,
        }
    }

    /// `p(x + h)`.
    fn translated(p: &Univariate<Rationals>, h: isize) -> Univariate<Rationals> {
        let step = Univariate::x() + Univariate::constant(Self::rational(h));
        p.coefficients()
            .iter()
            .rev()
            .fold(Univariate::zero(), |translated, c| {
                translated * step.clone() + Univariate::constant(c.clone())
            })
    }

    /// The integer roots of nonzero `p`.
    fn integer_roots(p: Univariate<Rationals>) -> BTreeSet<isize> {
        Polynomials::factor(p)
            .factors
            .into_iter()
            .filter_map(|(factor, _)| match factor.coefficients() {
                // NOTE: the factor is `e + c` with the root `-c`.
                [c, _] => Self::integer(&Rationals::negate(c.clone())),
                _ => None,
            })
            .collect()
    }

    /// A basis of the solutions `z / denominator` with `z` a polynomial,
    /// given a basis `numerators(M)` of the polynomial solutions of an
    /// operator `M`: the `z` are the polynomial solutions of
    /// `z \mapsto self \cdot (z / denominator)`.
    fn solutions_over(
        &self,
        denominator: &Univariate<Rationals>,
        numerators: impl FnOnce(&Self) -> Option<Vec<Univariate<Rationals>>>,
    ) -> Option<Vec<Frac<Polynomials>>> {
        let reciprocal = Functions::invert(Self::integral(denominator.clone()));
        // NOTE: the left multiple with polynomial coefficients has the
        // same solutions, and its products stay small.
        let cleared = Self::new(self.cleared().into_iter().map(Self::integral).collect());
        let solutions = numerators(&(cleared * Self::coefficient(reciprocal.clone())))?
            .into_iter()
            .map(|z| Functions::multiply(Self::integral(z), reciprocal.clone()))
            .collect();
        Some(solutions)
    }
}

impl OrePolynomial<Differentiation<Functions>> {
    /// A bound on the order of the pole of a rational solution at the
    /// roots of the irreducible `p`, for the nonzero operator with the
    /// polynomial coefficients `cleared`.
    ///
    /// Write `v_i` for the multiplicity of `p` in the coefficient `a_i`
    /// and `b = \min_i (v_i - i)`. For `u` with neither a zero nor a pole
    /// at the roots of `p`, the image of `p^e u` is `p^{e + b}` times a
    /// function congruent modulo `p` to
    /// `u \sum_{v_i - i = b} (a_i / p^{v_i}) (p')^i e (e - 1) \cdots
    /// (e - i + 1)`. So the exponent `e` of a solution is an integer root
    /// of that sum, the indicial polynomial at `p`, whose coefficients
    /// lie in the field of residues modulo `p`, and the bound is minus
    /// the least such root, or zero when none is negative.
    fn pole_order(cleared: &[Univariate<Rationals>], p: &Univariate<Rationals>) -> usize {
        let terms: Vec<(usize, isize, Univariate<Rationals>)> = cleared
            .iter()
            .enumerate()
            .filter(|(_, a)| !a.is_zero())
            .map(|(i, a)| {
                let (multiplicity, cofactor) = Self::split(a.clone(), p);
                (i, multiplicity as isize - i as isize, cofactor)
            })
            .collect();
        let least = terms.iter().map(|&(_, excess, _)| excess).min();
        // NOTE: a residue modulo `p` is zero exactly when each of its
        // coordinates on the powers of `x` is, so the indicial polynomial
        // is kept as one polynomial in `e` over the rationals per
        // coordinate, and its roots are their common roots.
        let mut coordinates = vec![Univariate::zero(); p.degree().unwrap_or(0)];
        for (i, _, cofactor) in terms
            .iter()
            .filter(|&&(_, excess, _)| Some(excess) == least)
        {
            let slope = p.clone().derive();
            let residue = (0..*i).fold(cofactor.clone() % p, |r, _| &r * &slope % p);
            let falling = (0..*i).fold(Univariate::one(), |falling, j| {
                falling * (Univariate::x() - Univariate::constant(Rationals::from_usize(j)))
            });
            for (coordinate, c) in coordinates.iter_mut().zip(residue.coefficients()) {
                *coordinate =
                    coordinate.clone() + Univariate::constant(c.clone()) * falling.clone();
            }
        }
        coordinates
            .into_iter()
            .filter(|coordinate| !coordinate.is_zero())
            .map(Self::integer_roots)
            .reduce(|common, roots| common.intersection(&roots).copied().collect())
            .and_then(|exponents| exponents.first().copied())
            .map_or(0, |least| usize::try_from(-least).unwrap_or(0))
    }

    /// The multiplicity `v` of the irreducible `p` in nonzero `a`, with
    /// the cofactor `a / p^v`.
    fn split(
        a: Univariate<Rationals>,
        p: &Univariate<Rationals>,
    ) -> (usize, Univariate<Rationals>) {
        let mut multiplicity = 0;
        let mut cofactor = a;
        loop {
            let (quotient, remainder) = cofactor.clone().div_rem(p);
            if !remainder.is_zero() {
                return (multiplicity, cofactor);
            }
            multiplicity += 1;
            cofactor = quotient;
        }
    }

    /// A universal denominator of `self \cdot y = 0`: a monic polynomial
    /// that the denominator of every rational solution divides. `None`
    /// for the zero operator, whose solutions have no common denominator.
    ///
    /// A rational solution has poles only at the roots of the leading
    /// coefficient, once the coefficients are polynomials. At the roots
    /// of each irreducible factor `p` of it the order of the pole is at
    /// most minus the least integer root of the indicial polynomial at
    /// `p`.
    pub fn universal_denominator(&self) -> Option<Univariate<Rationals>> {
        let cleared = self.cleared();
        let leading = cleared.last()?.clone();
        Some(Polynomials::factor(leading).factors.into_iter().fold(
            Univariate::one(),
            |denominator, (p, _)| {
                (0..Self::pole_order(&cleared, &p)).fold(denominator, |d, _| d * p.clone())
            },
        ))
    }

    /// A basis of the rational solutions of `self \cdot y = 0`, for a
    /// nonzero operator; empty when zero is the only one. `None` for the
    /// zero operator, which every rational function solves.
    pub fn rational_solutions(&self) -> Option<Vec<Frac<Polynomials>>> {
        self.solutions_over(&self.universal_denominator()?, Self::polynomial_solutions)
    }
}

impl OrePolynomial<Shift<Rationals>> {
    /// The natural numbers `h` such that `a(n)` and `b(n + h)` have a
    /// common root, for nonzero `a` and `b`.
    fn dispersions(a: &Univariate<Rationals>, b: &Univariate<Rationals>) -> BTreeSet<usize> {
        let irreducibles = |p: &Univariate<Rationals>| -> Vec<Univariate<Rationals>> {
            Polynomials::factor(p.clone())
                .factors
                .into_iter()
                .map(|(factor, _)| factor)
                .collect()
        };
        let (leading, trailing) = (irreducibles(a), irreducibles(b));
        let mut dispersions = BTreeSet::new();
        for (p, q) in leading
            .iter()
            .flat_map(|p| trailing.iter().map(move |q| (p, q)))
            .filter(|(p, q)| p.degree() == q.degree())
        {
            // NOTE: monic `q(n + h)` and `p(n)` of degree `d` agree on
            // the coefficient of `n^{d - 1}` only for
            // `h = (p_{d - 1} - q_{d - 1}) / d`.
            let ([.., p_next, _], [.., q_next, _]) = (p.coefficients(), q.coefficients()) else {
                continue;
            };
            let degree = Rationals::from_usize(p.coefficients().len() - 1);
            let difference = Rationals::add(p_next.clone(), Rationals::negate(q_next.clone()));
            let h = Rationals::multiply(difference, Rationals::invert(degree));
            if let Some(h) = Self::integer(&h)
                && let Ok(natural) = usize::try_from(h)
                && Self::translated(q, h) == *p
            {
                dispersions.insert(natural);
            }
        }
        dispersions
    }

    /// A universal denominator of the recurrence `self \cdot u = 0`: a
    /// monic polynomial that the denominator of every rational solution
    /// divides. `None` for the zero operator, whose solutions have no
    /// common denominator.
    ///
    /// For `a_0 u(n) + \ldots + a_r u(n + r) = 0` with polynomial
    /// coefficients and `a_0 a_r` nonzero, two poles of a solution that
    /// lie furthest apart, `h` apart, come from a root of `a_r(n - r)`
    /// and a root of `a_0(n + h)`. Abramov's algorithm goes through those
    /// `h` from the largest down and collects the common factors with
    /// all their translates in between.
    pub fn universal_denominator(&self) -> Option<Univariate<Rationals>> {
        let cleared = self.cleared();
        let lowest = cleared.iter().position(|a| !a.is_zero())?;
        // NOTE: `self = L S^{lowest}` with the lowest coefficient of `L`
        // nonzero, and `u` solves `self` exactly when `u(n + lowest)`
        // solves `L`, so a universal denominator of `L` is translated
        // back by `lowest`.
        let span = (cleared.len() - 1 - lowest) as isize;
        let mut leading = Self::translated(cleared.last()?, -span);
        let mut trailing = cleared[lowest].clone();
        let mut denominator = Univariate::one();
        for h in Self::dispersions(&leading, &trailing).into_iter().rev() {
            let h = h as isize;
            let common = Polynomials::gcd(leading.clone(), Self::translated(&trailing, h));
            leading = Polynomials::divide_exactly(leading, &common);
            trailing = Polynomials::divide_exactly(trailing, &Self::translated(&common, -h));
            denominator = (0..=h).fold(denominator, |d, i| d * Self::translated(&common, -i));
        }
        Some(Self::translated(&denominator, -(lowest as isize)))
    }

    /// A basis of the rational solutions of the recurrence
    /// `self \cdot u = 0`, for a nonzero operator; empty when zero is the
    /// only one. `None` for the zero operator, which every rational
    /// function solves.
    pub fn rational_solutions(&self) -> Option<Vec<Frac<Polynomials>>> {
        self.solutions_over(&self.universal_denominator()?, Self::polynomial_solutions)
    }
}

#[cfg(test)]
mod tests {
    use eqn_algebra::field::fraction::Fraction;
    use eqn_algebra::matrix::Matrix;
    use eqn_core::quotient::Quotient;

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
            operator(&["2", "4 x", "x^2"]),
            operator(&["x", "0", "x^2 + 1"]),
            operator(&["0", "x - 1", "x^2 - x"]),
            OrePolynomial::new(vec![function("1", "x"), function("x", "x + 1")]),
        ]
    }

    /// The operator `q \partial - p` of order one that annihilates
    /// nonzero `f`, where `p / q` is `(\partial \cdot f) / f` in lowest
    /// terms.
    fn annihilator<T>(f: &Frac<Polynomials>) -> OrePolynomial<T>
    where
        T: SkewDerivation<Coefficients = Functions>,
    {
        let ratio = Functions::multiply(T::act(f.clone()), Functions::invert(f.clone()));
        let fraction = ratio.into_representative();
        OrePolynomial::new(vec![
            Functions::negate(Quotient::new(Fraction::integral(
                fraction.numerator().clone(),
            ))),
            Quotient::new(Fraction::integral(fraction.denominator().clone())),
        ])
    }

    fn assert_annihilated<T>(operator: &OrePolynomial<T>, solutions: &[Frac<Polynomials>])
    where
        T: SkewDerivation<Coefficients = Functions>,
    {
        for solution in solutions {
            assert_ne!(*solution, Functions::zero());
            assert_eq!(
                operator.apply(solution.clone()),
                Functions::zero(),
                "{solution:?}"
            );
        }
    }

    fn planted() -> Vec<Frac<Polynomials>> {
        vec![
            function("1", "1"),
            function("x^2 + 1", "1"),
            function("1", "x"),
            function("1", "x^3"),
            function("x + 2", "x^2 - x"),
            function("1", "x^2 + 1"),
            function("x^3", "x^4 - 4 x^2 + 4"),
            function("2 x + 1", "x^2 + 3 x"),
            function("1", "4 x^2 + 8 x + 3"),
        ]
    }

    /// The planted functions and one whose recurrence of order one shows
    /// only its two poles furthest apart.
    fn planted_sequences() -> Vec<Frac<Polynomials>> {
        let mut sequences = planted();
        sequences.push(function("1", "x^4 + 6 x^3 + 11 x^2 + 6 x"));
        sequences
    }

    /// The dimension of the span of `functions` over the rationals: the
    /// rank of their numerators over a common denominator.
    fn rank(functions: Vec<&Frac<Polynomials>>) -> usize {
        let common = functions.iter().fold(Univariate::one(), |common, f| {
            common * f.representative().denominator().clone()
        });
        let numerators: Vec<Univariate<Rationals>> = functions
            .into_iter()
            .map(|f| {
                let scaled = Functions::multiply(
                    f.clone(),
                    Quotient::new(Fraction::integral(common.clone())),
                );
                scaled.into_representative().numerator().clone()
            })
            .collect();
        let width = numerators
            .iter()
            .map(|p| p.coefficients().len())
            .max()
            .unwrap_or(0);
        let mut matrix = Matrix::<Rationals>::zero(numerators.len().max(1), width.max(1));
        for (row, p) in numerators.iter().enumerate() {
            for (column, c) in p.coefficients().iter().enumerate() {
                *matrix.entry_mut(row, column) = c.clone();
            }
        }
        matrix.reduce_rows().len()
    }

    /// Whether `f` is a combination of `basis` over the rationals.
    fn spans(basis: &[Frac<Polynomials>], f: &Frac<Polynomials>) -> bool {
        rank(basis.iter().collect()) == rank(basis.iter().chain([f]).collect())
    }

    #[test]
    fn the_rational_solutions_of_a_differential_equation_are_independent_and_annihilated() {
        for l in operators::<D>() {
            let solutions = l.rational_solutions().unwrap();
            assert_annihilated(&l, &solutions);
            assert_eq!(rank(solutions.iter().collect()), solutions.len());
        }
    }

    #[test]
    fn the_rational_solutions_of_a_recurrence_are_independent_and_annihilated() {
        for l in operators::<S>() {
            let solutions = l.rational_solutions().unwrap();
            assert_annihilated(&l, &solutions);
            assert_eq!(rank(solutions.iter().collect()), solutions.len());
        }
    }

    #[test]
    fn a_rational_solution_of_a_differential_equation_multiplied_in_is_found() {
        for f in planted() {
            for l in operators::<D>() {
                let product = l * annihilator::<D>(&f);
                let solutions = product.rational_solutions().unwrap();
                assert_annihilated(&product, &solutions);
                assert!(spans(&solutions, &f), "{f:?}");
            }
        }
    }

    #[test]
    fn a_rational_solution_of_a_recurrence_multiplied_in_is_found() {
        for f in planted_sequences() {
            for l in operators::<S>() {
                let product = l * annihilator::<S>(&f);
                let solutions = product.rational_solutions().unwrap();
                assert_annihilated(&product, &solutions);
                assert!(spans(&solutions, &f), "{f:?}");
            }
        }
    }

    #[test]
    fn the_universal_denominator_is_a_multiple_of_the_denominator_of_a_solution() {
        for f in planted() {
            let denominator = f.representative().denominator().clone();
            for l in operators::<D>() {
                let universal = (l * annihilator::<D>(&f)).universal_denominator().unwrap();
                assert!((universal % &denominator).is_zero(), "{f:?}");
            }
        }
        for f in planted_sequences() {
            let denominator = f.representative().denominator().clone();
            for l in operators::<S>() {
                let universal = (l * annihilator::<S>(&f)).universal_denominator().unwrap();
                assert!((universal % &denominator).is_zero(), "{f:?}");
            }
        }
    }

    #[test]
    fn the_solutions_of_a_least_common_left_multiple_span_those_of_both() {
        let (f, g) = (function("1", "x^2 + x"), function("x^2 + 1", "1"));

        let differential = annihilator::<D>(&f).lclm(annihilator::<D>(&g));
        let solutions = differential.rational_solutions().unwrap();
        assert_eq!(solutions.len(), 2);
        assert!(spans(&solutions, &f) && spans(&solutions, &g));

        let recurrence = annihilator::<S>(&f).lclm(annihilator::<S>(&g));
        let solutions = recurrence.rational_solutions().unwrap();
        assert_eq!(solutions.len(), 2);
        assert!(spans(&solutions, &f) && spans(&solutions, &g));
    }

    #[test]
    fn an_euler_equation_with_negative_integer_exponents_has_their_powers() {
        // NOTE: `x^2 y'' + 4 x y' + 2 y = 0`, with the exponents `-1`
        // and `-2`.
        let equation = operator::<D>(&["2", "4 x", "x^2"]);

        assert_eq!(equation.universal_denominator(), Some(over_q("x^2")));
        let solutions = equation.rational_solutions().unwrap();
        assert_eq!(solutions.len(), 2);
        assert!(spans(&solutions, &function("1", "x")));
        assert!(spans(&solutions, &function("1", "x^2")));
    }

    #[test]
    fn the_equation_of_the_square_root_has_no_rational_solution() {
        // NOTE: `2 x y' - y = 0`.
        assert_eq!(
            operator::<D>(&["0 - 1", "2 x"]).rational_solutions(),
            Some(Vec::new())
        );
    }

    #[test]
    fn a_solution_may_have_its_poles_at_irrational_points() {
        // NOTE: `(x^2 - 2) y' + 2 x y = 0`.
        assert_eq!(
            operator::<D>(&["2 x", "x^2 - 2"]).rational_solutions(),
            Some(vec![function("1", "x^2 - 2")])
        );
    }

    #[test]
    fn the_recurrence_of_the_reciprocal_of_a_falling_factorial_has_it() {
        // NOTE: `(n + 2) u(n + 1) - n u(n) = 0`.
        let recurrence = operator::<S>(&["0 - x", "x + 2"]);

        assert_eq!(recurrence.universal_denominator(), Some(over_q("x^2 + x")));
        assert_eq!(
            recurrence.rational_solutions(),
            Some(vec![function("1", "x^2 + x")])
        );
    }

    #[test]
    fn the_universal_denominator_of_a_recurrence_fills_the_gap_between_distant_poles() {
        // NOTE: `(n + 4) u(n + 1) - n u(n) = 0`, where the leading and
        // the trailing coefficient show only the poles at `0` and `-3`.
        let recurrence = operator::<S>(&["0 - x", "x + 4"]);
        let denominator = over_q("x^4 + 6 x^3 + 11 x^2 + 6 x");

        assert_eq!(recurrence.universal_denominator(), Some(denominator));
        assert_eq!(
            recurrence.rational_solutions(),
            Some(vec![function("1", "x^4 + 6 x^3 + 11 x^2 + 6 x")])
        );
    }

    #[test]
    fn the_recurrence_of_the_factorial_has_no_rational_solution() {
        // NOTE: `u(n + 1) - (n + 1) u(n) = 0`.
        assert_eq!(
            operator::<S>(&["0 - x - 1", "1"]).rational_solutions(),
            Some(Vec::new())
        );
    }

    #[test]
    fn a_recurrence_without_its_lowest_terms_has_the_solutions_translated_back() {
        // NOTE: `(n + 1) u(n + 2) - n u(n + 1) = 0`, which `1 / n` solves
        // after `n + 1` is put for `n`.
        assert_eq!(
            operator::<S>(&["0", "0 - x", "x + 1"]).rational_solutions(),
            Some(vec![function("1", "x - 1")])
        );
    }

    #[test]
    fn the_polynomial_solutions_are_among_the_rational_ones() {
        for l in operators::<D>() {
            let rational = l.rational_solutions().unwrap();
            for p in l.polynomial_solutions().unwrap() {
                assert!(spans(&rational, &Quotient::new(Fraction::integral(p))));
            }
        }
        for l in operators::<S>() {
            let rational = l.rational_solutions().unwrap();
            for p in l.polynomial_solutions().unwrap() {
                assert!(spans(&rational, &Quotient::new(Fraction::integral(p))));
            }
        }
    }

    #[test]
    fn every_rational_function_solves_the_zero_operator() {
        assert_eq!(OrePolynomial::<D>::zero().rational_solutions(), None);
        assert_eq!(OrePolynomial::<S>::zero().rational_solutions(), None);
        assert_eq!(OrePolynomial::<D>::zero().universal_denominator(), None);
        assert_eq!(OrePolynomial::<S>::zero().universal_denominator(), None);
    }
}
