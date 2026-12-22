//! Linear ordinary differential equations
//! `a_0 y + a_1 y' + ... + a_n y^{(n)} = g` over the rationals, of any
//! order: a solution of the equation from a fundamental system of its
//! homogeneous part, by variation of parameters.
//!
//! # Mental model
//!
//! A linear equation `L y = g` is an operator `L` and a forcing `g`. The
//! solutions of `L y = 0` form a vector space of dimension equal to the
//! order, a fundamental system is a basis of it, and the general solution
//! of `L y = g` is any one solution plus a combination of the basis.
//! Variation of parameters finds that one solution from the basis: it lets
//! the constants of the combination vary as functions and solves for them
//! with the Wronskian.
//!
//! # Why this shape
//!
//! Finding a basis and using it are separate problems, with different
//! hypotheses, and the module takes the basis as an argument. The caller
//! brings a fundamental system from wherever it came (the characteristic
//! polynomial, a polynomial or Liouvillian solution, a guess), and the
//! module's contract is conditional on it: given a fundamental system, the
//! result is a solution. The hypothesis is not checked, because the
//! rewriter cannot always decide whether a function is a solution, and
//! [`LinearEquation::image`] is there for a caller who wants to look.
//!
//! # Examples
//!
//! The equation `y'' - y = x` has the basis `e^x, e^{-x}`. A particular
//! solution is computed from it, and applying the operator to the result
//! gives the forcing back:
//!
//! ```
//! use eqn_algebra::number::{QAdd, QMul};
//! use eqn_analysis::ElementaryExpr;
//! use eqn_analysis::linear::LinearEquation;
//! use eqn_analysis::rewriter::ElementaryRewriter;
//! use eqn_core::rewriter::Expression;
//! use eqn_core::symbol::Symbol;
//!
//! type Expr = ElementaryExpr<(QAdd, QMul)>;
//! let parse = |src: &str| src.parse::<Expr>().unwrap();
//! let rewriter = ElementaryRewriter::new();
//! let x = Symbol::new("x");
//!
//! let equation = LinearEquation::new(x, vec![parse("-1"), parse("0"), parse("1")], parse("x"));
//! let basis = [parse("exp(x)"), parse("exp(-x)")];
//!
//! let particular = equation.particular_solution(&basis).unwrap();
//! assert_eq!(equation.image(&particular), parse("x").rewritten(&rewriter));
//! ```
//!
//! A basis with the wrong number of functions is not a fundamental system,
//! and there is no solution to return:
//!
//! ```
//! use eqn_algebra::number::{QAdd, QMul};
//! use eqn_analysis::ElementaryExpr;
//! use eqn_analysis::linear::LinearEquation;
//! use eqn_core::symbol::Symbol;
//!
//! type Expr = ElementaryExpr<(QAdd, QMul)>;
//! let parse = |src: &str| src.parse::<Expr>().unwrap();
//!
//! let equation = LinearEquation::new(
//!     Symbol::new("x"),
//!     vec![parse("-1"), parse("0"), parse("1")],
//!     parse("x"),
//! );
//! assert_eq!(equation.particular_solution(&[parse("exp(x)")]), None);
//! ```
//!
//! # See also
//!
//! [`DifferentialEquation`](crate::differential_equation::DifferentialEquation)
//! for finding the basis of a homogeneous equation, `eqn_poly::ore` for the
//! operators `L` that [`LinearEquation::of_operator`] takes, and
//! [`ElementaryExpr::wronskian`] for the determinant it is built on.

use eqn_algebra::field::fraction::FractionField;
use eqn_algebra::number::{QAdd, QMul};
use eqn_algebra::ring::SemiRing;
use eqn_core::rewriter::{Expression, Rewriter};
use eqn_core::symbol::Symbol;
use eqn_poly::ore::{Differentiation, OrePolynomial};
use eqn_poly::univariate::UnivariateRing;

use crate::ElementaryExpr;
use crate::rewriter::ElementaryRewriter;

type Rationals = (QAdd, QMul);
type Expr = ElementaryExpr<Rationals>;
type Variable = Symbol<<Rationals as SemiRing>::Domain>;
type Operator = OrePolynomial<Differentiation<FractionField<UnivariateRing<Rationals>>>>;

/// The linear differential equation
/// `a_0 y + a_1 y' + ... + a_n y^{(n)} = g` for an unknown function `y`
/// of `x`, with functions of `x` as coefficients and right-hand side.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct LinearEquation {
    /// The independent variable `x`.
    pub independent: Variable,
    /// The coefficients `a_0, ..., a_n`, by the order of the derivative
    /// they multiply.
    pub coefficients: Vec<Expr>,
    /// The right-hand side `g`.
    pub forcing: Expr,
}

impl ElementaryExpr<Rationals> {
    /// The derivatives of orders `0, ..., n` in `x`.
    fn derivatives(&self, x: &Variable, n: usize) -> Vec<Self> {
        let rewriter = ElementaryRewriter::new();
        std::iter::successors(Some(rewriter.rewritten_expr(self.clone())), |derivative| {
            Some(rewriter.rewritten_expr(Self::d(x.clone(), derivative.clone())))
        })
        .take(n + 1)
        .collect()
    }

    /// The cofactors of the last row of the Wronskian matrix of
    /// `functions`: the Wronskian of the others, with the sign of the
    /// position.
    fn wronskian_cofactors(functions: &[Self], x: &Variable) -> Vec<Self> {
        (0..functions.len())
            .map(|i| {
                let mut others = functions.to_vec();
                others.remove(i);
                let minor = Self::wronskian(&others, x);
                match (functions.len() - 1 - i) % 2 {
                    0 => minor,
                    _ => Self::Neg(Box::new(minor)),
                }
            })
            .collect()
    }

    /// The Wronskian of `functions` of `x`: the determinant of the matrix
    /// whose row `i` holds their derivatives of order `i`. It vanishes
    /// when the functions are linearly dependent over the constants.
    ///
    /// NOTE: the determinant is expanded along its last row, which takes
    /// time factorial in the number of functions.
    pub fn wronskian(functions: &[Self], x: &Variable) -> Self {
        let Some(order) = functions.len().checked_sub(1) else {
            return Self::Const(Rationals::one());
        };
        let products = functions
            .iter()
            .zip(Self::wronskian_cofactors(functions, x))
            .map(|(f, cofactor)| {
                let highest = f.derivatives(x, order).swap_remove(order);
                Self::Mul(vec![highest, cofactor])
            })
            .collect();
        ElementaryRewriter::new().rewritten_expr(Self::Add(products))
    }
}

impl LinearEquation {
    /// The equation `a_0 y + a_1 y' + ... + a_n y^{(n)} = forcing` in
    /// the variable `independent`, for `coefficients` the list
    /// `a_0, ..., a_n`.
    pub fn new(independent: Variable, coefficients: Vec<Expr>, forcing: Expr) -> Self {
        Self {
            independent,
            coefficients,
            forcing,
        }
    }

    /// The equation `L y = forcing` for a differential operator `L` with
    /// rational functions of `independent` as coefficients.
    pub fn of_operator(operator: &Operator, independent: Variable, forcing: Expr) -> Self {
        let coefficients = operator
            .coefficients()
            .iter()
            .map(|a| Expr::of_rational_function(a, &independent))
            .collect();
        Self::new(independent, coefficients, forcing)
    }

    /// The order `n` of the highest derivative with a coefficient other
    /// than zero, or `None` when every coefficient is zero.
    pub fn order(&self) -> Option<usize> {
        let rewriter = ElementaryRewriter::new();
        let zero = Expr::Const(Rationals::zero());
        self.coefficients
            .iter()
            .rposition(|a| rewriter.rewritten_expr(a.clone()) != zero)
    }

    /// The left-hand side `a_0 y + a_1 y' + ... + a_n y^{(n)}` at the
    /// function `y` of `x`.
    pub fn image(&self, y: &Expr) -> Expr {
        let derivatives = y.derivatives(&self.independent, self.coefficients.len());
        let terms = self
            .coefficients
            .iter()
            .zip(derivatives)
            .map(|(a, derivative)| Expr::Mul(vec![a.clone(), derivative]))
            .collect();
        ElementaryRewriter::new().rewritten_expr(Expr::Add(terms))
    }

    /// A solution of the equation, by variation of parameters:
    /// `y = \sum_i y_i \int W_i g / (a_n W)` for the Wronskian `W` of
    /// `basis` and its cofactors `W_i` along the last row. The hypothesis
    /// is that `basis` is a fundamental system `y_1, ..., y_n` of the
    /// homogeneous equation: as many solutions of it as its order,
    /// linearly independent over the constants.
    ///
    /// `None` when every coefficient is zero, when `basis` has not as
    /// many functions as the order, or when its Wronskian is zero.
    ///
    /// Integrals are evaluated as far as [`ElementaryExpr::integrated`]
    /// goes.
    ///
    /// NOTE: that the functions of `basis` solve the homogeneous
    /// equation is not checked, because the rewriter does not decide it;
    /// [`Self::image`] of each is then zero.
    pub fn particular_solution(&self, basis: &[Expr]) -> Option<Expr> {
        let rewriter = ElementaryRewriter::new();
        let x = &self.independent;
        let order = self.order()?;
        if basis.len() != order {
            return None;
        }
        let wronskian = Expr::wronskian(basis, x);
        if wronskian == Expr::Const(Rationals::zero()) {
            return None;
        }
        let density = Expr::Mul(vec![
            self.forcing.clone(),
            self.coefficients[order].clone().pow(-1),
            wronskian.pow(-1),
        ]);
        if order == 0 {
            return Some(rewriter.rewritten_expr(density));
        }
        let terms = basis
            .iter()
            .zip(Expr::wronskian_cofactors(basis, x))
            .map(|(y, cofactor)| {
                let parameter = rewriter
                    .rewritten_expr(Expr::Mul(vec![cofactor, density.clone()]))
                    .integrated(x);
                Expr::Mul(vec![y.clone(), parameter])
            })
            .collect();
        Some(rewriter.rewritten_expr(Expr::Add(terms)))
    }

    /// The general solution `\sum_i C_i y_i + y_p` with the arbitrary
    /// constants `parameters`, for the solution `y_p` that
    /// [`Self::particular_solution`] finds from `basis`, under the same
    /// hypothesis and `None` in the same cases.
    ///
    /// # Panics
    ///
    /// Panics if `parameters` has not one symbol for each function of
    /// `basis`, or if one of them is the independent variable or occurs
    /// in the equation or in `basis`.
    pub fn general_solution(&self, basis: &[Expr], parameters: &[Variable]) -> Option<Expr> {
        assert_eq!(
            parameters.len(),
            basis.len(),
            "each function of the fundamental system takes one arbitrary constant"
        );
        let given = self.coefficients.iter().chain(basis).chain([&self.forcing]);
        assert!(
            parameters.iter().all(|parameter| {
                *parameter != self.independent
                    && given.clone().all(|e| !e.contains_symbol(parameter))
            }),
            "the arbitrary constants must be fresh symbols"
        );
        let mut terms = vec![self.particular_solution(basis)?];
        terms.extend(
            basis
                .iter()
                .zip(parameters)
                .map(|(y, parameter)| Expr::Mul(vec![Expr::Symbol(parameter.clone()), y.clone()])),
        );
        Some(ElementaryRewriter::new().rewritten_expr(Expr::Add(terms)))
    }
}

#[cfg(test)]
mod tests {
    use eqn_algebra::field::fraction::Fraction;
    use eqn_core::quotient::Quotient;
    use eqn_poly::Polynomial;
    use eqn_poly::univariate::Univariate;

    use super::*;

    fn expr(src: &str) -> Expr {
        src.parse().unwrap()
    }

    fn rewrite(src: &str) -> Expr {
        ElementaryRewriter::new().rewritten_expr(expr(src))
    }

    fn x() -> Variable {
        Symbol::new("x")
    }

    fn equation(coefficients: &[&str], forcing: &str) -> LinearEquation {
        let coefficients = coefficients.iter().copied().map(expr).collect();
        LinearEquation::new(x(), coefficients, expr(forcing))
    }

    fn functions(sources: &[&str]) -> Vec<Expr> {
        sources.iter().copied().map(expr).collect()
    }

    /// Equations with a fundamental system of the homogeneous part.
    const SOLVED: [(&[&str], &str, &[&str]); 9] = [
        (&["2", "0 - 2 x", "x^2"], "x^3", &["x", "x^2"]),
        (&["1", "0 - 2", "1"], "exp(x) / x", &["exp(x)", "x exp(x)"]),
        (&["0 - 1", "0", "1"], "x", &["exp(x)", "exp(0 - x)"]),
        (&["2", "0 - 3", "1"], "exp(3 x)", &["exp(x)", "exp(2 x)"]),
        (&["2", "0 - 3", "1"], "sin(x)", &["exp(x)", "exp(2 x)"]),
        (&["0", "0", "0", "1"], "x", &["1", "x", "x^2"]),
        (&["0 - 1", "x"], "x^3", &["x"]),
        (
            &["0 - 2", "1", "2", "0 - 1"],
            "x^2 exp(3 x)",
            &["exp(x)", "exp(0 - x)", "exp(2 x)"],
        ),
        (&["x"], "sin(x)", &[]),
    ];

    #[test]
    fn the_wronskian_is_the_determinant_of_the_derivatives() {
        assert_eq!(Expr::wronskian(&[], &x()), expr("1"));
        assert_eq!(Expr::wronskian(&functions(&["x^3"]), &x()), rewrite("x^3"));
        assert_eq!(
            Expr::wronskian(&functions(&["x", "x^2"]), &x()),
            rewrite("x^2")
        );
        assert_eq!(
            Expr::wronskian(&functions(&["exp(x)", "exp(2 x)"]), &x()),
            rewrite("exp(x) exp(2 x)")
        );
        assert_eq!(
            Expr::wronskian(&functions(&["1", "x", "x^2"]), &x()),
            expr("2")
        );
        assert_eq!(
            Expr::wronskian(&functions(&["sin(x)", "cos(x)"]), &x()),
            rewrite("0 - sin(x)^2 - cos(x)^2")
        );
    }

    #[test]
    fn the_wronskian_of_dependent_functions_vanishes() {
        for dependent in [
            &["x", "2 x"][..],
            &["exp(x)", "x", "3 x - exp(x)"],
            &["0"],
            &["sin(x)", "cos(x)", "sin(x) + cos(x)"],
        ] {
            assert_eq!(
                Expr::wronskian(&functions(dependent), &x()),
                expr("0"),
                "{dependent:?}"
            );
        }
    }

    #[test]
    fn each_function_of_a_fundamental_system_solves_the_homogeneous_equation() {
        for (coefficients, forcing, basis) in SOLVED {
            let equation = equation(coefficients, forcing);
            for y in functions(basis) {
                assert_eq!(equation.image(&y), expr("0"), "{coefficients:?}");
            }
        }
    }

    #[test]
    fn variation_of_parameters_gives_a_solution_of_the_equation() {
        for (coefficients, forcing, basis) in SOLVED {
            let equation = equation(coefficients, forcing);
            let solution = equation
                .particular_solution(&functions(basis))
                .unwrap_or_else(|| panic!("{coefficients:?} has a fundamental system"));
            assert_eq!(
                equation.image(&solution),
                rewrite(forcing),
                "{coefficients:?} = {forcing}"
            );
        }
    }

    #[test]
    fn a_solution_is_in_closed_form_when_the_integrals_close() {
        for (coefficients, forcing, basis, solution) in [
            (
                &["2", "0 - 2 x", "x^2"][..],
                "x^3",
                &["x", "x^2"][..],
                "x^3 / 2",
            ),
            (
                &["1", "0 - 2", "1"],
                "exp(x) / x",
                &["exp(x)", "x exp(x)"],
                "x exp(x) log(x) - x exp(x)",
            ),
            (
                &["0 - 1", "0", "1"],
                "x",
                &["exp(x)", "exp(0 - x)"],
                "0 - x",
            ),
            (
                &["2", "0 - 3", "1"],
                "exp(3 x)",
                &["exp(x)", "exp(2 x)"],
                "exp(3 x) / 2",
            ),
            (&["0", "0", "0", "1"], "x", &["1", "x", "x^2"], "x^4 / 24"),
            (&["x"], "sin(x)", &[], "sin(x) / x"),
        ] {
            assert_eq!(
                equation(coefficients, forcing).particular_solution(&functions(basis)),
                Some(rewrite(solution)),
                "{coefficients:?} = {forcing}"
            );
        }
    }

    #[test]
    fn an_integral_that_does_not_close_stays_in_the_solution() {
        let solution = equation(&["2", "0 - 3", "1"], "sin(x)")
            .particular_solution(&functions(&["exp(x)", "exp(2 x)"]))
            .unwrap();

        assert!(
            solution
                .descendants()
                .any(|node| matches!(node, Expr::Integral { .. }))
        );
    }

    #[test]
    fn the_general_solution_solves_the_equation_for_every_constant() {
        for (coefficients, forcing, basis) in SOLVED {
            let equation = equation(coefficients, forcing);
            let parameters: Vec<Variable> = (1..=basis.len())
                .map(|i| Symbol::new(format!("C{i}")))
                .collect();
            let solution = equation
                .general_solution(&functions(basis), &parameters)
                .unwrap();
            for parameter in &parameters {
                assert!(solution.contains_symbol(parameter), "{coefficients:?}");
            }
            assert_eq!(
                equation.image(&solution),
                rewrite(forcing),
                "{coefficients:?} = {forcing}"
            );
        }
    }

    #[test]
    fn functions_that_are_no_fundamental_system_give_no_solution() {
        let second_order = equation(&["2", "0 - 2 x", "x^2"], "x^3");

        assert_eq!(second_order.order(), Some(2));
        assert_eq!(second_order.particular_solution(&functions(&["x"])), None);
        assert_eq!(
            second_order.particular_solution(&functions(&["x", "2 x"])),
            None
        );
        assert_eq!(
            second_order.particular_solution(&functions(&["x", "x^2", "x^3"])),
            None
        );
    }

    #[test]
    fn the_order_ignores_coefficients_that_vanish() {
        assert_eq!(equation(&["1", "x", "x - x"], "0").order(), Some(1));
        assert_eq!(equation(&["0", "x - x"], "x").order(), None);
        assert_eq!(
            equation(&["0", "x - x"], "x").particular_solution(&[]),
            None
        );
        assert_eq!(
            equation(&["0 - 1", "x", "x - x"], "x^3").particular_solution(&functions(&["x"])),
            Some(rewrite("x^3 / 2"))
        );
    }

    #[test]
    fn an_operator_and_its_coefficient_list_give_the_same_images() {
        let coefficients = ["2", "0 - 2 x", "x^2"];
        let operator = OrePolynomial::new(
            coefficients
                .iter()
                .map(|src| {
                    let p = src.parse::<Polynomial<Rationals>>().unwrap();
                    Quotient::new(Fraction::integral(Univariate::try_from(p).unwrap()))
                })
                .collect(),
        );
        let from_operator = LinearEquation::of_operator(&operator, x(), expr("x^3"));
        let from_list = equation(&coefficients, "x^3");

        for y in functions(&["x", "x^2", "exp(x)", "sin(x) / x"]) {
            assert_eq!(from_operator.image(&y), from_list.image(&y));
        }
    }

    #[test]
    #[should_panic(expected = "fresh symbols")]
    fn an_arbitrary_constant_cannot_occur_in_the_equation() {
        equation(&["0 - 1", "x"], "x^3").general_solution(&functions(&["x"]), &[x()]);
    }

    #[test]
    #[should_panic(expected = "one arbitrary constant")]
    fn the_arbitrary_constants_are_as_many_as_the_functions() {
        equation(&["0 - 1", "x"], "x^3").general_solution(&functions(&["x"]), &[]);
    }
}
