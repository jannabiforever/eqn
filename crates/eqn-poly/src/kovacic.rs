//! Liouvillian solutions of second-order linear differential equations
//! with rational-function coefficients over the rationals, by the first
//! case of Kovacic's algorithm: solutions `y` whose logarithmic derivative
//! `y' / y` is a rational function.

use eqn_algebra::differential::DifferentialRing;
use eqn_algebra::field::Field;
use eqn_algebra::field::fraction::{Frac, Fraction, FractionField};
use eqn_algebra::number::{Q, QAdd, QMul};
use eqn_algebra::ring::domain::UniqueFactorizationDomain;
use eqn_algebra::ring::{Ring, SemiRing};
use eqn_core::quotient::Quotient;
use eqn_core::set::Z;

use crate::ore::{Differentiation, OrePolynomial};
use crate::univariate::{Univariate, UnivariateRing};

type Rationals = (QAdd, QMul);
type Polynomials = UnivariateRing<Rationals>;
type Functions = FractionField<Polynomials>;
type Function = Frac<Polynomials>;

/// What is known about the Liouvillian solutions of `L \cdot y = 0` for a
/// differential operator `L` of order two over `\mathbb{Q}(x)`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum LiouvillianSolution {
    /// A rational function `u` such that `y = \exp \int u` is a solution:
    /// `L = M \cdot (\partial - u)` for an operator `M` of order one.
    Exponential(Function),
    /// A proof that zero is the only Liouvillian solution: the orders of
    /// the poles rule out every case of Kovacic's theorem.
    Nonexistent,
    /// Neither: either there is no solution with `y' / y` in
    /// `\mathbb{Q}(x)` and a solution algebraic over that of higher degree
    /// is not ruled out, or the search needs irrational numbers.
    Undecided,
}

/// The equation `z'' = r z` with `r = numerator / denominator` in lowest
/// terms and nonzero.
struct ReducedEquation {
    numerator: Univariate<Rationals>,
    denominator: Univariate<Rationals>,
}

/// One choice at a pole `c`: the exponent `\alpha_c` and the part of
/// `z' / z` with poles at `c`.
type FiniteChoice = (Q, Function);

/// One choice at infinity: the exponent `\alpha_\infty` and the polynomial
/// part of `z' / z`.
type InfiniteChoice = (Q, Univariate<Rationals>);

impl ReducedEquation {
    /// `a / b`.
    fn ratio(a: &Q, b: &Q) -> Q {
        Rationals::multiply(a.clone(), Rationals::invert(b.clone()))
    }

    /// `a - b`.
    fn difference(a: Q, b: Q) -> Q {
        Rationals::add(a, Rationals::negate(b))
    }

    /// `n / 2`.
    fn half(n: usize) -> Q {
        Self::ratio(&Rationals::from_usize(n), &Rationals::from_usize(2))
    }

    /// `numerator / denominator`.
    fn fraction(numerator: Univariate<Rationals>, denominator: Univariate<Rationals>) -> Function {
        Quotient::new(Fraction::new(numerator, denominator))
    }

    /// The rational square root, if there is one.
    fn square_root(q: &Q) -> Option<Q> {
        let fraction = q.representative();
        let root = |n: &Z| (*n >= Z::from(0)).then(|| n.sqrt()).filter(|r| r * r == *n);
        let numerator = root(fraction.numerator())?;
        let denominator = root(fraction.denominator())?;
        Some(Quotient::new(Fraction::new(numerator, denominator)))
    }

    /// The two roots `1/2 \pm 1/2 \sqrt{1 + 4 b}` of
    /// `\alpha (\alpha - 1) = b`, if they are rational.
    fn exponents(b: &Q) -> Option<[Q; 2]> {
        let discriminant = Rationals::add(
            Rationals::one(),
            Rationals::multiply(Rationals::from_usize(4), b.clone()),
        );
        let half_root = Rationals::multiply(Self::half(1), Self::square_root(&discriminant)?);
        Some([
            Rationals::add(Self::half(1), half_root.clone()),
            Self::difference(Self::half(1), half_root),
        ])
    }

    /// The first `terms` coefficients of the power series `a / b` at zero,
    /// for `b(0) \ne 0`.
    fn series(a: &[Q], b: &[Q], terms: usize) -> Vec<Q> {
        let mut quotient: Vec<Q> = Vec::with_capacity(terms);
        for k in 0..terms {
            let known = (1..=k.min(b.len() - 1)).fold(Rationals::zero(), |sum, i| {
                Rationals::add(
                    sum,
                    Rationals::multiply(b[i].clone(), quotient[k - i].clone()),
                )
            });
            let target = Self::difference(a.get(k).cloned().unwrap_or_else(Rationals::zero), known);
            quotient.push(Self::ratio(&target, &b[0]));
        }
        quotient
    }

    /// The power series `w` with `w^2 = q` up to the length of `q`, if its
    /// constant term is rational.
    fn series_square_root(q: &[Q]) -> Option<Vec<Q>> {
        let leading = Self::square_root(&q[0])?;
        let double = Rationals::multiply(Rationals::from_usize(2), leading.clone());
        let mut w = vec![leading];
        for k in 1..q.len() {
            let cross = (1..k).fold(Rationals::zero(), |sum, i| {
                Rationals::add(sum, Rationals::multiply(w[i].clone(), w[k - i].clone()))
            });
            w.push(Self::ratio(&Self::difference(q[k].clone(), cross), &double));
        }
        Some(w)
    }

    /// The coefficients of `p(c + h)` as a polynomial in `h`.
    fn shifted(p: &Univariate<Rationals>, c: &Q) -> Vec<Q> {
        let step: Univariate<Rationals> = Univariate::new(vec![c.clone(), Rationals::one()]);
        p.coefficients()
            .iter()
            .rev()
            .fold(Univariate::zero(), |sum, a| {
                sum * step.clone() + Univariate::constant(a.clone())
            })
            .into_coefficients()
    }

    /// The order of `r` at infinity: the degree of the denominator minus
    /// that of the numerator.
    fn order_at_infinity(&self) -> isize {
        // NOTE: degrees of polynomials in memory are far below
        // `isize::MAX`.
        let degree = |p: &Univariate<Rationals>| p.degree().unwrap_or(0) as isize;
        degree(&self.denominator) - degree(&self.numerator)
    }

    /// The choices at the poles in the roots of the irreducible `factor`
    /// of the denominator, of the given multiplicity, which is one or
    /// even. `None` when they are not rational.
    fn finite_choices(
        &self,
        factor: &Univariate<Rationals>,
        multiplicity: usize,
    ) -> Option<Vec<FiniteChoice>> {
        if multiplicity == 1 {
            // NOTE: the exponent at a simple pole is one, so the conjugate
            // roots of `p` together contribute `p' / p` and `\deg p`.
            let degree = Rationals::from_usize(factor.degree()?);
            let part = Self::fraction(factor.clone().derive(), factor.clone());
            return Some(vec![(degree, part)]);
        }
        let [constant, slope] = factor.coefficients() else {
            return None;
        };
        let pole = Rationals::negate(Self::ratio(constant, slope));
        let local = Univariate::new(vec![Rationals::negate(pole.clone()), Rationals::one()]);
        let power = |n: usize| (0..n).fold(Univariate::one(), |product, _| product * local.clone());

        // NOTE: `r = h^{-2 \nu} q(h)` with `h = x - c` and `q(0) \ne 0`.
        let nu = multiplicity / 2;
        let cofactor = Self::shifted(&self.denominator, &pole).split_off(multiplicity);
        let q = Self::series(&Self::shifted(&self.numerator, &pole), &cofactor, nu);
        if nu == 1 {
            let simple = |alpha: Q| {
                let part = Self::fraction(Univariate::constant(alpha.clone()), local.clone());
                (alpha, part)
            };
            return Some(Self::exponents(&q[0])?.map(simple).into());
        }

        // NOTE: `\sqrt{r} = h^{-\nu} w(h)`. With the sign `s`, the part of
        // `z' / z` at the pole is `s (w_0 h^{-\nu} + ... + w_{\nu - 2} h^{-2})`
        // plus `\alpha / h` for `\alpha = s w_{\nu - 1} + \nu / 2`.
        let w = Self::series_square_root(&q)?;
        let choice = |negative: bool| {
            let signed = |a: &Q| match negative {
                true => Rationals::negate(a.clone()),
                false => a.clone(),
            };
            let alpha = Rationals::add(signed(&w[nu - 1]), Self::half(nu));
            let part = w[..nu - 1].iter().enumerate().fold(
                Self::fraction(Univariate::constant(alpha.clone()), local.clone()),
                |sum, (i, a)| {
                    let term = Self::fraction(Univariate::constant(signed(a)), power(nu - i));
                    Functions::add(sum, term)
                },
            );
            (alpha, part)
        };
        Some(vec![choice(false), choice(true)])
    }

    /// The choices at infinity, where the order of `r` is even or above
    /// two. `None` when they are not rational.
    fn infinite_choices(&self) -> Option<Vec<InfiniteChoice>> {
        let order = self.order_at_infinity();
        if order > 2 {
            return Some(vec![
                (Rationals::zero(), Univariate::zero()),
                (Rationals::one(), Univariate::zero()),
            ]);
        }
        if order == 2 {
            let b = Self::ratio(self.numerator.leading()?, self.denominator.leading()?);
            let flat = |alpha: Q| (alpha, Univariate::zero());
            return Some(Self::exponents(&b)?.map(flat).into());
        }

        // NOTE: `r = x^{2 \nu} q(1 / x)` and `\sqrt{r} = x^\nu w(1 / x)`.
        // With the sign `s`, the polynomial part of `z' / z` is
        // `s (w_0 x^\nu + ... + w_\nu)` and
        // `\alpha = s w_{\nu + 1} - \nu / 2`.
        let nu = order.unsigned_abs() / 2;
        let reversed = |p: &Univariate<Rationals>| -> Vec<Q> {
            p.coefficients().iter().rev().cloned().collect()
        };
        let q = Self::series(
            &reversed(&self.numerator),
            &reversed(&self.denominator),
            nu + 2,
        );
        let w = Self::series_square_root(&q)?;
        let choice = |negative: bool| {
            let signed = |a: &Q| match negative {
                true => Rationals::negate(a.clone()),
                false => a.clone(),
            };
            let alpha = Self::difference(signed(&w[nu + 1]), Self::half(nu));
            let polynomial = Univariate::new(w[..=nu].iter().rev().map(signed).collect());
            (alpha, polynomial)
        };
        Some(vec![choice(false), choice(true)])
    }

    /// A rational `z' / z` built from one choice at every place, if the
    /// choices leave a polynomial factor of `z` that exists.
    fn candidate(&self, finite: &[&FiniteChoice], infinite: &InfiniteChoice) -> Option<Function> {
        let weight = finite.iter().fold(Rationals::zero(), |sum, (alpha, _)| {
            Rationals::add(sum, alpha.clone())
        });
        let degree = Self::difference(infinite.0.clone(), weight);
        let degree = degree.representative();
        if *degree.denominator() != Z::from(1) || *degree.numerator() < Z::from(0) {
            return None;
        }

        // NOTE: `z = P \exp \int \omega` solves `z'' = r z` exactly when
        // `P'' + 2 \omega P' + (\omega' + \omega^2 - r) P = 0`.
        let omega = finite.iter().fold(
            Quotient::new(Fraction::integral(infinite.1.clone())),
            |sum, (_, part)| Functions::add(sum, part.clone()),
        );
        let r = Self::fraction(self.numerator.clone(), self.denominator.clone());
        let potential = Functions::add(
            Functions::add(
                Functions::derive(omega.clone(), &()),
                Functions::multiply(omega.clone(), omega.clone()),
            ),
            Functions::negate(r),
        );
        let double = Functions::add(omega.clone(), omega.clone());
        let operator: OrePolynomial<Differentiation<Functions>> =
            OrePolynomial::new(vec![potential, double, Functions::one()]);
        let polynomial = operator.polynomial_solutions()?.into_iter().next()?;
        let logarithmic = Self::fraction(polynomial.clone().derive(), polynomial);
        Some(Functions::add(omega, logarithmic))
    }

    /// What is known about the Liouvillian solutions of `z'' = r z`, with
    /// `z' / z` in place of `y' / y`.
    fn solution(&self) -> LiouvillianSolution {
        let poles = Polynomials::factor(self.denominator.clone()).factors;
        let orders: Vec<usize> = poles.iter().map(|(_, m)| m.get()).collect();
        let at_infinity = self.order_at_infinity();

        // NOTE: the necessary conditions of Kovacic's theorem for a
        // solution with `z' / z` algebraic of degree 1, of degree 2, and
        // of degree 4, 6 or 12.
        let first = orders.iter().all(|m| *m == 1 || m % 2 == 0)
            && (at_infinity % 2 == 0 || at_infinity > 2);
        let second = orders.iter().any(|m| *m == 2 || (*m > 2 && m % 2 == 1));
        let third = orders.iter().all(|m| *m <= 2) && at_infinity >= 2;
        let otherwise = match second || third {
            true => LiouvillianSolution::Undecided,
            false => LiouvillianSolution::Nonexistent,
        };
        if !first {
            return otherwise;
        }

        let finite: Option<Vec<Vec<FiniteChoice>>> = poles
            .iter()
            .map(|(factor, m)| self.finite_choices(factor, m.get()))
            .collect();
        let (Some(finite), Some(infinite)) = (finite, self.infinite_choices()) else {
            return LiouvillianSolution::Undecided;
        };
        let mut families: Vec<Vec<&FiniteChoice>> = vec![Vec::new()];
        for choices in &finite {
            families = families
                .into_iter()
                .flat_map(|family| {
                    choices.iter().map(move |choice| {
                        let mut longer = family.clone();
                        longer.push(choice);
                        longer
                    })
                })
                .collect();
        }
        families
            .iter()
            .flat_map(|family| infinite.iter().map(move |choice| (family, choice)))
            .find_map(|(family, choice)| self.candidate(family, choice))
            .map_or(otherwise, LiouvillianSolution::Exponential)
    }
}

impl OrePolynomial<Differentiation<Functions>> {
    /// What is known about the Liouvillian solutions of `self \cdot y = 0`
    /// for an operator of order two, by the first case of Kovacic's
    /// algorithm: a solution with `y' / y` in `\mathbb{Q}(x)`, found
    /// whenever one exists and the exponents and the poles of order above
    /// one are rational.
    ///
    /// # Panics
    ///
    /// Panics if the order of `self` is not two.
    pub fn liouvillian_solution(&self) -> LiouvillianSolution {
        let [c, b, a] = self.coefficients() else {
            panic!("Kovacic's algorithm is for operators of order two");
        };

        // NOTE: `y = z \exp(-\int p / 2)` turns `y'' + p y' + q y = 0`
        // into `z'' = r z` with `r = p^2 / 4 + p' / 2 - q`.
        let leading = Functions::invert(a.clone());
        let half = Quotient::new(Fraction::integral(Univariate::constant(
            ReducedEquation::half(1),
        )));
        let shift = Functions::multiply(half, Functions::multiply(b.clone(), leading.clone()));
        let r = Functions::add(
            Functions::add(
                Functions::multiply(shift.clone(), shift.clone()),
                Functions::derive(shift.clone(), &()),
            ),
            Functions::negate(Functions::multiply(c.clone(), leading)),
        );
        let back = |u: Function| Functions::add(u, Functions::negate(shift.clone()));
        if r == Functions::zero() {
            return LiouvillianSolution::Exponential(back(r));
        }
        let fraction = r.into_representative();
        let reduced = ReducedEquation {
            numerator: fraction.numerator().clone(),
            denominator: fraction.denominator().clone(),
        };
        match reduced.solution() {
            LiouvillianSolution::Exponential(u) => LiouvillianSolution::Exponential(back(u)),
            unknown => unknown,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::Polynomial;

    type Operator = OrePolynomial<Differentiation<Functions>>;

    fn over_q(src: &str) -> Univariate<Rationals> {
        Univariate::try_from(src.parse::<Polynomial<Rationals>>().unwrap()).unwrap()
    }

    fn function(numerator: &str, denominator: &str) -> Function {
        Quotient::new(Fraction::new(over_q(numerator), over_q(denominator)))
    }

    /// The operator `\partial^2 - r` of the equation `y'' = r y`.
    fn reduced(numerator: &str, denominator: &str) -> Operator {
        Operator::new(vec![
            Functions::negate(function(numerator, denominator)),
            Functions::zero(),
            Functions::one(),
        ])
    }

    /// `\partial - u`, which annihilates `\exp \int u`.
    fn annihilator(u: Function) -> Operator {
        Operator::new(vec![Functions::negate(u), Functions::one()])
    }

    /// Whether `\exp \int u` is found for `operator` with a `u` that the
    /// operator is right divisible by.
    fn finds_a_right_factor(operator: &Operator) -> bool {
        match operator.liouvillian_solution() {
            LiouvillianSolution::Exponential(u) => {
                operator.clone().right_div_rem(&annihilator(u)).1 == Operator::zero()
            }
            _ => false,
        }
    }

    #[test]
    fn the_airy_equation_has_no_liouvillian_solution() {
        assert_eq!(
            reduced("x", "1").liouvillian_solution(),
            LiouvillianSolution::Nonexistent
        );
        assert_eq!(
            reduced("x^3 + 1", "1").liouvillian_solution(),
            LiouvillianSolution::Nonexistent
        );
    }

    #[test]
    fn exponentials_of_polynomials_are_found() {
        // NOTE: `e^{\pm x}`, `e^{x^2 / 2}`, `x e^{x^2 / 2}` and
        // `e^{x^3 / 3}`.
        for r in ["1", "4", "x^2 + 1", "x^2 + 3", "x^4 + 2*x"] {
            assert!(finds_a_right_factor(&reduced(r, "1")), "y'' = ({r}) y");
        }
    }

    #[test]
    fn powers_and_essential_singularities_are_found() {
        // NOTE: `x^2`, `x^{1/2}`, `e^{1/x}`, `x^2 - 2` and
        // `e^x / x`.
        for (numerator, denominator) in [
            ("2", "x^2"),
            ("0 - 1", "4*x^2"),
            ("2*x + 1", "x^4"),
            ("2", "x^2 - 2"),
            ("x^2 - 2*x + 2", "x^2"),
        ] {
            let operator = reduced(numerator, denominator);
            assert!(
                finds_a_right_factor(&operator),
                "y'' = ({numerator}) / ({denominator}) y"
            );
        }
    }

    #[test]
    fn the_solution_of_a_vanishing_reduced_equation_is_a_polynomial() {
        assert!(finds_a_right_factor(&reduced("0", "1")));
    }

    #[test]
    fn a_product_of_first_order_operators_with_rational_poles_has_its_factor_found() {
        let functions = [
            function("0", "1"),
            function("1", "1"),
            function("x", "1"),
            function("1", "x"),
            function("0 - 3", "2*x"),
            function("x^2 + 1", "x - 1"),
            function("1", "x^2"),
            function("2*x", "x^2 - 1"),
            function("1", "x^3 - x^2"),
        ];
        for u in &functions {
            for v in &functions {
                let operator = annihilator(v.clone()) * annihilator(u.clone());
                assert!(finds_a_right_factor(&operator), "v = {v:?}, u = {u:?}");
            }
        }
    }

    #[test]
    fn scaling_the_operator_keeps_the_solution() {
        let operator = Operator::coefficient(function("x^2 + 1", "x"))
            * annihilator(function("1", "x"))
            * annihilator(function("x", "1"));
        assert!(finds_a_right_factor(&operator));
    }

    #[test]
    fn irrational_exponents_are_left_undecided() {
        // NOTE: `y'' = y / x^2` has the solutions `x^{(1 \pm \sqrt{5}) / 2}`.
        assert_eq!(
            reduced("1", "x^2").liouvillian_solution(),
            LiouvillianSolution::Undecided
        );
    }

    #[test]
    fn an_irrational_leading_coefficient_is_left_undecided() {
        // NOTE: `y'' = -y` has the solutions `e^{\pm i x}`.
        assert_eq!(
            reduced("0 - 1", "1").liouvillian_solution(),
            LiouvillianSolution::Undecided
        );
    }

    #[test]
    fn a_pole_of_odd_order_above_two_leaves_only_the_second_case_open() {
        assert_eq!(
            reduced("1", "x^3").liouvillian_solution(),
            LiouvillianSolution::Undecided
        );
    }

    #[test]
    #[should_panic(expected = "Kovacic's algorithm is for operators of order two")]
    fn an_operator_of_order_one_is_rejected() {
        annihilator(function("1", "x")).liouvillian_solution();
    }
}
