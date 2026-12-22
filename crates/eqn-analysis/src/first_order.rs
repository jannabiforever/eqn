//! First-order ordinary differential equations over the rationals, solved
//! by reduction to integrals. An equation `y' = f(x, y)` is solved when it
//! is linear, by an integrating factor; separable, by separating the
//! variables; a Bernoulli equation, through `v = y^{1 - n}`; or
//! homogeneous, through `u = y / x`. An equation `M \, dx + N \, dy = 0`
//! is solved when it is exact, by a potential of the differential form.
//! Integrals that do not close stay unevaluated.
//!
//! # Mental model
//!
//! Every method here turns an equation about a function into an equation
//! about its antiderivative. A linear equation becomes one integral through
//! an integrating factor, a separable one is `\int dy / h = \int g \, dx`,
//! a Bernoulli or homogeneous one is a substitution that makes it one of
//! those, and an exact one is the statement that a differential form is
//! `dF`. So the solver is a short dispatch over shapes of the slope, and the
//! work is in the integrals.
//!
//! # Why this shape
//!
//! The two equations are different objects. [`FirstOrderEquation`] is
//! `y' = f(x, y)`, a slope field, and [`PfaffianEquation`] is
//! `M \, dx + N \, dy = 0`, a differential form. The second does not single
//! out which variable is the function, so the same curves can be found with
//! `x` as the unknown, and exactness is a property of the form and not of
//! either slope. Each converts to the other where that is meaningful, so a
//! method is written once on whichever object it is natural for.
//!
//! A shape test is a question to the rewriter ("is the slope free of `y`
//! after dividing out `x`?"), and its answer is `None` when the rewriter
//! cannot show it. The solution is a
//! [`FirstOrderSolution`], so a family that is only implicit, or an
//! equation outside the classes, is a value and not a panic.
//!
//! # Examples
//!
//! A linear equation `y' = a + b y` is solved by an integrating factor, and
//! the arbitrary constant is a symbol the caller names:
//!
//! ```
//! use eqn_algebra::number::{QAdd, QMul};
//! use eqn_analysis::ElementaryExpr;
//! use eqn_analysis::first_order::FirstOrderEquation;
//! use eqn_core::symbol::Symbol;
//!
//! type Expr = ElementaryExpr<(QAdd, QMul)>;
//! let (x, y, c) = (Symbol::new("x"), Symbol::new("y"), Symbol::new("C"));
//!
//! let equation = FirstOrderEquation::new(x, y, "y + exp(x)".parse::<Expr>().unwrap());
//! assert!(equation.linear_coefficients().is_some());
//! assert_eq!(equation.solution(&c).to_string(), "C*exp(x) + x*exp(x)");
//! ```
//!
//! A form `M \, dx + N \, dy` with `M_y = N_x` is exact, and the solution is
//! a level curve of its potential:
//!
//! ```
//! use eqn_algebra::number::{QAdd, QMul};
//! use eqn_analysis::ElementaryExpr;
//! use eqn_analysis::first_order::PfaffianEquation;
//! use eqn_core::symbol::Symbol;
//!
//! type Expr = ElementaryExpr<(QAdd, QMul)>;
//! let (x, y, c) = (Symbol::new("x"), Symbol::new("y"), Symbol::new("C"));
//!
//! let m = "2 x y".parse::<Expr>().unwrap();
//! let n = "x^2 + 3 y^2".parse::<Expr>().unwrap();
//! let equation = PfaffianEquation::new(x, y, m, n);
//! assert!(equation.is_exact());
//! assert_eq!(equation.solution(&c).to_string(), "-1*C + x^2*y + y^3 = 0");
//! ```
//!
//! # See also
//!
//! [`DifferentialEquation::first_order`](crate::differential_equation::DifferentialEquation::first_order)
//! to get a [`FirstOrderEquation`] from an equation as written, and
//! [`ElementaryExpr::integrated`] for the integrals every method ends in.

use std::fmt;

use eqn_algebra::field::fraction::Fraction;
use eqn_algebra::number::{Q, QAdd, QMul};
use eqn_algebra::ring::SemiRing;
use eqn_core::rewriter::{Expression, Rewriter};
use eqn_core::set::Z;
use eqn_core::symbol::Symbol;

use crate::rewriter::ElementaryRewriter;
use crate::{Elementary, ElementaryExpr};

type Rationals = (QAdd, QMul);
type Expr = ElementaryExpr<Rationals>;
type Variable = Symbol<<Rationals as SemiRing>::Domain>;

/// The differential equation `y' = f(x, y)` for an unknown function `y`
/// of `x`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct FirstOrderEquation {
    /// The independent variable `x`.
    pub independent: Variable,
    /// The unknown function `y`, written as a symbol.
    pub dependent: Variable,
    /// The slope `f(x, y)`.
    pub slope: Expr,
}

/// The equation `M \, dx + N \, dy = 0` between the variables `x` and
/// `y`: its solutions are the curves along which the differential form
/// vanishes. Where `N` is not zero they are the graphs of the solutions
/// of `y' = -M / N`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PfaffianEquation {
    /// The independent variable `x`.
    pub independent: Variable,
    /// The unknown function `y`, written as a symbol.
    pub dependent: Variable,
    /// The coefficient `M(x, y)` of `dx`.
    pub m: Expr,
    /// The coefficient `N(x, y)` of `dy`.
    pub n: Expr,
}

/// The general solution of a [`FirstOrderEquation`] or of a
/// [`PfaffianEquation`], with one arbitrary constant.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum FirstOrderSolution {
    /// `y` equals the expression, which is free of `y`.
    Explicit(Expr),
    /// The expression in `x` and `y` vanishes along every solution of
    /// the family.
    ///
    /// NOTE: constant solutions `y = y_0` at the zeros of the factor in
    /// `y` of a separable equation are not part of the family.
    Implicit(Expr),
    /// The equation is of none of the supported types.
    Unknown,
}

/// An explicit solution is written as the expression that `y` equals, an
/// implicit one as the equation `e = 0` of its first integral, and an
/// equation of no supported type as `unknown`.
impl fmt::Display for FirstOrderSolution {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Explicit(value) => write!(f, "{value}"),
            Self::Implicit(integral) => write!(f, "{integral} = 0"),
            Self::Unknown => f.write_str("unknown"),
        }
    }
}

impl FirstOrderEquation {
    /// The equation `y' = slope` in the variable `independent` for the
    /// unknown `dependent`.
    pub fn new(independent: Variable, dependent: Variable, slope: Expr) -> Self {
        Self {
            independent,
            dependent,
            slope,
        }
    }

    /// The coefficients `(a, b)`, free of `y`, with `f = a + b y`, when
    /// the equation is linear.
    pub fn linear_coefficients(&self) -> Option<(Expr, Expr)> {
        let rewriter = ElementaryRewriter::new();
        let y = Expr::Symbol(self.dependent.clone());
        let b = rewriter.rewritten_expr(Expr::d(self.dependent.clone(), self.slope.clone()));
        if b.contains_symbol(&self.dependent) {
            return None;
        }
        let rest = Expr::Add(vec![
            self.slope.clone(),
            Expr::Neg(Box::new(Expr::Mul(vec![b.clone(), y]))),
        ]);
        let a = rewriter.rewritten_expr(rest);
        (!a.contains_symbol(&self.dependent)).then_some((a, b))
    }

    /// The factors `(g, h)` with `f = g(x) h(y)`, `g` free of `y` and
    /// `h` free of `x`, when the slope is written as such a product.
    ///
    /// NOTE: the factors are read off the products, powers and negations
    /// of the slope as written, so `x (y + 1)` separates and its
    /// expansion `x y + x` does not.
    pub fn separated(&self) -> Option<(Expr, Expr)> {
        let (mut g, mut h) = (Vec::new(), Vec::new());
        self.separate(&self.slope, &mut g, &mut h)
            .then_some((Expr::Mul(g), Expr::Mul(h)))
    }

    /// Sorts the factors of `f` into those free of `y` and those free of
    /// `x`; false when a factor holds both.
    fn separate(&self, f: &Expr, g: &mut Vec<Expr>, h: &mut Vec<Expr>) -> bool {
        if !f.contains_symbol(&self.dependent) {
            g.push(f.clone());
            return true;
        }
        if !f.contains_symbol(&self.independent) {
            h.push(f.clone());
            return true;
        }
        match f {
            Expr::Mul(factors) => factors.iter().all(|factor| self.separate(factor, g, h)),
            Expr::Neg(inner) => {
                g.push(Expr::Neg(Box::new(Expr::Const(Rationals::one()))));
                self.separate(inner, g, h)
            }
            Expr::Pow { base, exponent } => {
                let (mut g_base, mut h_base) = (Vec::new(), Vec::new());
                let separates = self.separate(base, &mut g_base, &mut h_base);
                g.push(Expr::Mul(g_base).pow(*exponent));
                h.push(Expr::Mul(h_base).pow(*exponent));
                separates
            }
            _ => false,
        }
    }

    /// The degree in `y` of a product of powers of `y` and factors free
    /// of `y`; `None` for any other expression.
    fn degree(&self, term: &Expr) -> Option<isize> {
        if !term.contains_symbol(&self.dependent) {
            return Some(0);
        }
        match term {
            Expr::Symbol(_) => Some(1),
            Expr::Neg(inner) => self.degree(inner),
            Expr::Mul(factors) => factors
                .iter()
                .try_fold(0, |sum, factor| Some(sum + self.degree(factor)?)),
            Expr::Pow { base, exponent } => Some(self.degree(base)? * exponent),
            _ => None,
        }
    }

    /// The coefficients `(a, b)`, free of `y`, and the exponent `n`
    /// other than `0` and `1` with `f = b y + a y^n`, when the equation
    /// is a Bernoulli equation.
    pub fn bernoulli_coefficients(&self) -> Option<(Expr, Expr, isize)> {
        let rewriter = ElementaryRewriter::new();
        let terms = match rewriter.rewritten_expr(self.slope.clone()) {
            Expr::Add(terms) => terms,
            term => vec![term],
        };
        let one = Expr::Const(Rationals::one());
        let (mut a, mut b, mut n) = (Vec::new(), Vec::new(), None);
        for term in terms {
            let degree = self.degree(&term)?;
            let coefficient = term.substituted(self.dependent.clone(), &one);
            match degree {
                0 => return None,
                1 => b.push(coefficient),
                _ if n.is_none_or(|n| n == degree) => {
                    n = Some(degree);
                    a.push(coefficient);
                }
                _ => return None,
            }
        }
        Some((
            rewriter.rewritten_expr(Expr::Add(a)),
            rewriter.rewritten_expr(Expr::Add(b)),
            n?,
        ))
    }

    /// The function `\varphi`, written in the symbol `y`, with
    /// `f(x, y) = \varphi(y / x)`, when the slope is homogeneous of
    /// degree zero.
    ///
    /// NOTE: the slope is tested by rewriting `f(x, x y)`, so a
    /// denominator that is a sum, as in `(x + y) / (x - y)`, hides the
    /// homogeneity.
    pub fn homogeneous_profile(&self) -> Option<Expr> {
        let scaled = Expr::Mul(vec![
            Expr::Symbol(self.independent.clone()),
            Expr::Symbol(self.dependent.clone()),
        ]);
        let profile = ElementaryRewriter::new().rewritten_expr(
            self.slope
                .clone()
                .substituted(self.dependent.clone(), &scaled),
        );
        (!profile.contains_symbol(&self.independent)).then_some(profile)
    }

    /// Sorts the factors of `f`, as written, into those of a numerator
    /// and those of a denominator.
    fn quotient(f: &Expr, numerator: &mut Vec<Expr>, denominator: &mut Vec<Expr>) {
        match f {
            Expr::Mul(factors) => factors
                .iter()
                .for_each(|factor| Self::quotient(factor, numerator, denominator)),
            Expr::Neg(inner) => {
                numerator.push(Expr::Neg(Box::new(Expr::Const(Rationals::one()))));
                Self::quotient(inner, numerator, denominator);
            }
            Expr::Pow { base, exponent } if *exponent < 0 => {
                denominator.push((**base).clone().pow(-exponent));
            }
            factor => numerator.push(factor.clone()),
        }
    }

    /// The equation `-P \, dx + Q \, dy = 0` for the slope `f = P / Q`.
    ///
    /// NOTE: `Q` is the product of the factors with a negative exponent
    /// in the slope as written, so a sum of two quotients is all
    /// numerator.
    pub fn pfaffian(&self) -> PfaffianEquation {
        let (mut numerator, mut denominator) = (Vec::new(), Vec::new());
        Self::quotient(&self.slope, &mut numerator, &mut denominator);
        PfaffianEquation::new(
            self.independent.clone(),
            self.dependent.clone(),
            Expr::Neg(Box::new(Expr::Mul(numerator))),
            Expr::Mul(denominator),
        )
    }

    /// The integrating factor `E = \exp \int b` of `y' = a + b y` and
    /// the integral `\int a / E`.
    fn integrating_factor(&self, a: Expr, b: Expr) -> (Expr, Expr) {
        let rewriter = ElementaryRewriter::new();
        let x = &self.independent;
        let factor = rewriter.rewritten_expr(Expr::elementary(Elementary::Exp, b.integrated(x)));
        let particular = rewriter
            .rewritten_expr(Expr::Mul(vec![a, factor.clone().pow(-1)]))
            .integrated(x);
        (factor, particular)
    }

    /// The general solution with the arbitrary constant `parameter`, by
    /// the first type that applies:
    ///
    /// - linear, `y' = a + b y`: `y = E (C + \int a / E)` with `E = \exp \int
    ///   b`;
    /// - separable, `y' = g(x) h(y)`: `\int 1 / h \, dy - \int g \, dx - C =
    ///   0`.
    /// - Bernoulli, `y' = b y + a y^n`: `y^{1 - n} / E - \int (1 - n) a / E - C
    ///   = 0` with `E = \exp \int (1 - n) b`;
    /// - homogeneous, `y' = \varphi(y / x)`: `G(y / x) - \log x - C = 0` with
    ///   `G = \int 1 / (\varphi(u) - u) \, du`, when `G` closes;
    /// - exact, `f = P / Q` with `-P \, dx + Q \, dy` the differential of a
    ///   function `F`: `F - C = 0`, when [`PfaffianEquation::potential`] finds
    ///   `F` for [`Self::pfaffian`].
    ///
    /// Integrals are evaluated as far as [`ElementaryExpr::integrated`]
    /// goes.
    ///
    /// # Panics
    ///
    /// Panics if `parameter` is one of the two variables or occurs in
    /// the slope.
    pub fn solution(&self, parameter: &Variable) -> FirstOrderSolution {
        assert!(
            *parameter != self.independent
                && *parameter != self.dependent
                && !self.slope.contains_symbol(parameter),
            "the arbitrary constant must be a fresh symbol"
        );
        match self.solution_by_slope(parameter) {
            FirstOrderSolution::Unknown => self
                .pfaffian()
                .level_curves(parameter)
                .map_or(FirstOrderSolution::Unknown, FirstOrderSolution::Implicit),
            solution => solution,
        }
    }

    /// The general solution when the slope is of one of the types
    /// linear, separable, Bernoulli and homogeneous.
    fn solution_by_slope(&self, parameter: &Variable) -> FirstOrderSolution {
        let rewriter = ElementaryRewriter::new();
        let x = &self.independent;
        let constant = Expr::Symbol(parameter.clone());

        let zero = Expr::Const(Rationals::zero());

        if let Some((a, b)) = self.linear_coefficients() {
            let (factor, particular) = self.integrating_factor(a, b);
            let y = Expr::Mul(vec![factor, Expr::Add(vec![constant, particular])]);
            return FirstOrderSolution::Explicit(rewriter.rewritten_expr(y));
        }
        if let Some((g, h)) = self.separated()
            && rewriter.rewritten_expr(h.clone()) != zero
        {
            let relation = Expr::Add(vec![
                h.pow(-1).integrated(&self.dependent),
                Expr::Neg(Box::new(g.integrated(x))),
                Expr::Neg(Box::new(constant)),
            ]);
            return FirstOrderSolution::Implicit(rewriter.rewritten_expr(relation));
        }
        if let Some((a, b, n)) = self.bernoulli_coefficients() {
            let scale = Expr::Const(Q::new(Fraction::integral(Z::from(1 - n))));
            let (factor, particular) = self
                .integrating_factor(Expr::Mul(vec![scale.clone(), a]), Expr::Mul(vec![scale, b]));
            let relation = Expr::Add(vec![
                Expr::Mul(vec![
                    Expr::Symbol(self.dependent.clone()).pow(1 - n),
                    factor.pow(-1),
                ]),
                Expr::Neg(Box::new(particular)),
                Expr::Neg(Box::new(constant)),
            ]);
            return FirstOrderSolution::Implicit(rewriter.rewritten_expr(relation));
        }
        if let Some(profile) = self.homogeneous_profile() {
            let y = Expr::Symbol(self.dependent.clone());
            let gap =
                rewriter.rewritten_expr(Expr::Add(vec![profile, Expr::Neg(Box::new(y.clone()))]));
            let ratio = Expr::Mul(vec![y, Expr::Symbol(x.clone()).pow(-1)]);
            let integral = match gap == zero {
                true => return FirstOrderSolution::Unknown,
                false => gap.pow(-1).integrated(&self.dependent),
            };
            let closes = std::iter::once(&integral)
                .chain(integral.descendants())
                .all(|node| !matches!(node, Expr::Integral { .. }));
            if closes {
                let relation = Expr::Add(vec![
                    integral.substituted(self.dependent.clone(), &ratio),
                    Expr::Neg(Box::new(Expr::elementary(
                        Elementary::Log,
                        Expr::Symbol(x.clone()),
                    ))),
                    Expr::Neg(Box::new(constant)),
                ]);
                return FirstOrderSolution::Implicit(rewriter.rewritten_expr(relation));
            }
        }
        FirstOrderSolution::Unknown
    }
}

impl PfaffianEquation {
    /// The equation `m \, dx + n \, dy = 0` in the variables
    /// `independent`, for `x`, and `dependent`, for `y`.
    pub fn new(independent: Variable, dependent: Variable, m: Expr, n: Expr) -> Self {
        Self {
            independent,
            dependent,
            m,
            n,
        }
    }

    /// Whether the differential form is closed,
    /// `\partial M / \partial y = \partial N / \partial x`, as far as
    /// the rewriter decides it.
    pub fn is_exact(&self) -> bool {
        let gap = Expr::Add(vec![
            Expr::d(self.dependent.clone(), self.m.clone()),
            Expr::Neg(Box::new(Expr::d(self.independent.clone(), self.n.clone()))),
        ]);
        ElementaryRewriter::new().rewritten_expr(gap) == Expr::Const(Rationals::zero())
    }

    /// A function `F` with `\partial F / \partial s = a` and
    /// `\partial F / \partial t = b`, found by integrating `a` in `s`:
    /// `F = A + \int (b - \partial A / \partial t) \, dt` with
    /// `A = \int a \, ds`, when the integrand in `t` comes out free of
    /// `s`.
    fn potential_through(a: &Expr, s: &Variable, b: &Expr, t: &Variable) -> Option<Expr> {
        let rewriter = ElementaryRewriter::new();
        let partial = rewriter.rewritten_expr(a.clone()).integrated(s);
        let rest = rewriter.rewritten_expr(Expr::Add(vec![
            b.clone(),
            Expr::Neg(Box::new(Expr::d(t.clone(), partial.clone()))),
        ]));
        (!rest.contains_symbol(s))
            .then(|| rewriter.rewritten_expr(Expr::Add(vec![partial, rest.integrated(t)])))
    }

    /// A potential of the differential form: a function `F` with
    /// `\partial F / \partial x = M` and `\partial F / \partial y = N`,
    /// so that the solutions of the equation are the level curves of
    /// `F`. `None` when the equation is not exact, or when neither the
    /// integral of `M` in `x` nor that of `N` in `y` goes far enough to
    /// tell what is left of the other coefficient.
    ///
    /// Integrals are evaluated as far as [`ElementaryExpr::integrated`]
    /// goes.
    pub fn potential(&self) -> Option<Expr> {
        let (x, y) = (&self.independent, &self.dependent);
        if !self.is_exact() {
            return None;
        }
        Self::potential_through(&self.m, x, &self.n, y)
            .or_else(|| Self::potential_through(&self.n, y, &self.m, x))
    }

    /// The relation `F - C = 0` for a potential `F` that is not a
    /// constant.
    fn level_curves(&self, parameter: &Variable) -> Option<Expr> {
        let potential = self.potential()?;
        let varies = potential.contains_symbol(&self.independent)
            || potential.contains_symbol(&self.dependent);
        varies.then(|| {
            ElementaryRewriter::new().rewritten_expr(Expr::Add(vec![
                potential,
                Expr::Neg(Box::new(Expr::Symbol(parameter.clone()))),
            ]))
        })
    }

    /// The equation `y' = -M / N`, or `None` when `N` is zero.
    pub fn slope_form(&self) -> Option<FirstOrderEquation> {
        let zero = Expr::Const(Rationals::zero());
        (ElementaryRewriter::new().rewritten_expr(self.n.clone()) != zero).then(|| {
            let slope = Expr::Neg(Box::new(Expr::Mul(vec![
                self.m.clone(),
                self.n.clone().pow(-1),
            ])));
            FirstOrderEquation::new(self.independent.clone(), self.dependent.clone(), slope)
        })
    }

    /// The general solution with the arbitrary constant `parameter`:
    /// the level curves `F - C = 0` of a potential when
    /// [`Self::potential`] finds one, and otherwise what
    /// [`FirstOrderEquation::solution`] finds for [`Self::slope_form`].
    ///
    /// # Panics
    ///
    /// Panics if `parameter` is one of the two variables or occurs in a
    /// coefficient.
    pub fn solution(&self, parameter: &Variable) -> FirstOrderSolution {
        assert!(
            *parameter != self.independent
                && *parameter != self.dependent
                && !self.m.contains_symbol(parameter)
                && !self.n.contains_symbol(parameter),
            "the arbitrary constant must be a fresh symbol"
        );
        if let Some(relation) = self.level_curves(parameter) {
            return FirstOrderSolution::Implicit(relation);
        }
        self.slope_form()
            .map_or(FirstOrderSolution::Unknown, |equation| {
                equation.solution_by_slope(parameter)
            })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn expr(src: &str) -> Expr {
        src.parse().unwrap()
    }

    fn rewrite(e: Expr) -> Expr {
        ElementaryRewriter::new().rewritten_expr(e)
    }

    fn equation(slope: &str) -> FirstOrderEquation {
        FirstOrderEquation::new(Symbol::new("x"), Symbol::new("y"), expr(slope))
    }

    fn solution(slope: &str) -> FirstOrderSolution {
        equation(slope).solution(&Symbol::new("C"))
    }

    /// `y' - f(x, y)` along `y = value`.
    fn defect(slope: &str, value: &Expr) -> Expr {
        let slope = expr(slope).substituted(Symbol::new("y"), value);
        rewrite(Expr::Add(vec![
            Expr::d(Symbol::new("x"), value.clone()),
            Expr::Neg(Box::new(slope)),
        ]))
    }

    #[test]
    fn solutions_print_as_a_value_or_a_first_integral() {
        assert_eq!(solution("2").to_string(), "C + 2*x");
        assert_eq!(solution("x * y").to_string(), "C*exp(1/2*x^2)");
        assert_eq!(solution("x + y^3").to_string(), "unknown");
        assert_eq!(
            solution("x * y^2").to_string(),
            "-1*C + -1/2*x^2 + -1/y = 0"
        );
        assert_eq!(
            solution("x / y").to_string(),
            "-1*C + -1/2*x^2 + 1/2*y^2 = 0"
        );
    }

    #[test]
    fn an_explicit_solution_of_a_linear_equation_satisfies_it() {
        for slope in [
            "y",
            "2 y + x",
            "x^2",
            "y / x + x",
            "sin(x) y",
            "cos(x) - y",
            "0 - 2 y / x + exp(x)",
        ] {
            let FirstOrderSolution::Explicit(value) = solution(slope) else {
                panic!("{slope} is linear");
            };
            assert!(!value.contains_symbol(&Symbol::new("y")), "{slope}");
            assert!(value.contains_symbol(&Symbol::new("C")), "{slope}");
            assert_eq!(defect(slope, &value), expr("0"), "{slope}");
        }
    }

    #[test]
    fn exponential_growth_is_solved_in_closed_form() {
        assert_eq!(
            solution("3 y"),
            FirstOrderSolution::Explicit(rewrite(expr("C exp(3 x)")))
        );
        assert_eq!(
            solution("x^2"),
            FirstOrderSolution::Explicit(rewrite(expr("C + x^3 / 3")))
        );
    }

    #[test]
    fn an_implicit_solution_of_a_separable_equation_is_constant_along_the_flow() {
        // NOTE: `F(x, y) = 0` along solutions exactly when
        // `F_x + F_y f = 0`.
        for slope in ["x y^2", "x / y", "exp(x) exp(y)", "sin(x) / cos(y)", "y^3"] {
            let FirstOrderSolution::Implicit(relation) = solution(slope) else {
                panic!("{slope} is separable and not linear");
            };
            assert!(relation.contains_symbol(&Symbol::new("C")), "{slope}");
            let along = Expr::Add(vec![
                Expr::d(Symbol::new("x"), relation.clone()),
                Expr::Mul(vec![Expr::d(Symbol::new("y"), relation), expr(slope)]),
            ]);
            assert_eq!(rewrite(along), expr("0"), "{slope}");
        }
    }

    #[test]
    fn a_bernoulli_relation_is_constant_along_the_flow() {
        for slope in [
            "y + x y^3",
            "y / x - y^2",
            "sin(x) y + exp(x) / y",
            "x y + y^-2",
        ] {
            assert!(
                equation(slope).bernoulli_coefficients().is_some(),
                "{slope}"
            );
            let FirstOrderSolution::Implicit(relation) = solution(slope) else {
                panic!("{slope} is a Bernoulli equation");
            };
            assert!(relation.contains_symbol(&Symbol::new("C")), "{slope}");
            let along = Expr::Add(vec![
                Expr::d(Symbol::new("x"), relation.clone()),
                Expr::Mul(vec![Expr::d(Symbol::new("y"), relation), expr(slope)]),
            ]);
            assert_eq!(rewrite(along), expr("0"), "{slope}");
        }
    }

    #[test]
    fn the_bernoulli_coefficients_rebuild_the_slope() {
        let (a, b, n) = equation("2 y / x - x^2 y^3")
            .bernoulli_coefficients()
            .unwrap();

        assert_eq!(
            (a, b, n),
            (rewrite(expr("0 - x^2")), rewrite(expr("2 / x")), 3)
        );
        assert_eq!(equation("x + y^2").bernoulli_coefficients(), None);
        assert_eq!(equation("y + y^2 + y^3").bernoulli_coefficients(), None);
        assert_eq!(equation("y + sin(y)").bernoulli_coefficients(), None);
    }

    #[test]
    fn a_homogeneous_relation_is_constant_along_the_flow_on_a_curve() {
        // NOTE: the rewriter does not cancel sums in a denominator, so
        // `F_x + F_y f` is compared with zero as a rational function of
        // `x` along the curve `y = x^2 + 1`.
        let slope = "y^2 / x^2 + 3 y / x + 1";
        assert_eq!(
            equation(slope).homogeneous_profile(),
            Some(rewrite(expr("y^2 + 3 y + 1")))
        );
        let FirstOrderSolution::Implicit(relation) = solution(slope) else {
            panic!("{slope} is homogeneous");
        };
        let along = Expr::Add(vec![
            rewrite(Expr::d(Symbol::new("x"), relation.clone())),
            Expr::Mul(vec![
                rewrite(Expr::d(Symbol::new("y"), relation)),
                expr(slope),
            ]),
        ])
        .substituted(Symbol::new("y"), &expr("x^2 + 1"));

        assert_eq!(
            along.as_rational_function(&Symbol::new("x")),
            expr("0").as_rational_function(&Symbol::new("x"))
        );
    }

    #[test]
    fn a_homogeneous_equation_whose_integral_does_not_close_is_unknown() {
        assert!(
            equation("exp(y^2 / x^2) + y / x")
                .homogeneous_profile()
                .is_some()
        );
        assert_eq!(
            solution("exp(y^2 / x^2) + y / x"),
            FirstOrderSolution::Unknown
        );
    }

    #[test]
    fn a_product_separates_as_written_and_not_once_expanded() {
        assert!(equation("x * (y^2 + 1)").separated().is_some());
        assert!(equation("x y^2 + x").separated().is_none());
    }

    #[test]
    fn a_slope_that_mixes_the_variables_inside_a_function_is_unknown() {
        assert_eq!(solution("sin(x y)"), FirstOrderSolution::Unknown);
        assert_eq!(solution("x + y^2"), FirstOrderSolution::Unknown);
        assert_eq!(equation("x + y").homogeneous_profile(), None);
    }

    fn pfaffian(m: &str, n: &str) -> PfaffianEquation {
        PfaffianEquation::new(Symbol::new("x"), Symbol::new("y"), expr(m), expr(n))
    }

    #[test]
    fn a_potential_has_the_coefficients_of_the_form_as_partial_derivatives() {
        for (m, n) in [
            ("2 x y + 1", "x^2 + 3 y^2"),
            ("y cos(x) + 2 x exp(y)", "sin(x) + x^2 exp(y) - 1"),
            ("y cos(x y)", "x cos(x y)"),
            ("exp(x) sin(y) + 1 / x", "exp(x) cos(y)"),
            ("2 x / y", "0 - x^2 / y^2"),
            ("2 x y exp(x^2 y)", "x^2 exp(x^2 y)"),
            ("sin(x)^2", "cos(y)^2"),
            ("1 / x^2 + 1 / (x - 1)", "1 / y"),
        ] {
            let equation = pfaffian(m, n);
            assert!(equation.is_exact(), "{m}, {n}");
            let potential = equation
                .potential()
                .unwrap_or_else(|| panic!("{m}, {n} has a potential"));
            for (variable, coefficient) in [("x", m), ("y", n)] {
                assert_eq!(
                    rewrite(Expr::d(Symbol::new(variable), potential.clone())),
                    rewrite(expr(coefficient)),
                    "{m}, {n}"
                );
            }
        }
    }

    #[test]
    fn an_exact_equation_is_solved_by_the_level_curves_of_its_potential() {
        assert_eq!(
            pfaffian("2 x y + 1", "x^2 + 3 y^2").solution(&Symbol::new("C")),
            FirstOrderSolution::Implicit(rewrite(expr("x^2 y + x + y^3 - C")))
        );
        assert_eq!(
            pfaffian("y cos(x y)", "x cos(x y)").solution(&Symbol::new("C")),
            FirstOrderSolution::Implicit(rewrite(expr("sin(x y) - C")))
        );
    }

    #[test]
    fn a_form_that_is_not_closed_has_no_potential() {
        for (m, n) in [("y", "0 - x"), ("x y", "x^2"), ("sin(y)", "cos(x)")] {
            assert!(!pfaffian(m, n).is_exact(), "{m}, {n}");
            assert_eq!(pfaffian(m, n).potential(), None, "{m}, {n}");
        }
    }

    #[test]
    fn an_equation_that_is_not_exact_is_solved_through_its_slope() {
        let FirstOrderSolution::Explicit(value) =
            pfaffian("y", "0 - x").solution(&Symbol::new("C"))
        else {
            panic!("y' = y / x is linear");
        };

        assert_eq!(defect("y / x", &value), expr("0"));
        assert_eq!(
            pfaffian("x + y^2", "1").solution(&Symbol::new("C")),
            FirstOrderSolution::Unknown
        );
    }

    #[test]
    fn the_zero_form_and_a_form_without_dy_have_no_family_of_solutions() {
        assert_eq!(
            pfaffian("0", "0").solution(&Symbol::new("C")),
            FirstOrderSolution::Unknown
        );
        assert_eq!(pfaffian("x y", "y - y").slope_form(), None);
        assert_eq!(
            pfaffian("x y", "y - y").solution(&Symbol::new("C")),
            FirstOrderSolution::Unknown
        );
    }

    #[test]
    fn a_slope_written_as_a_quotient_is_solved_when_its_form_is_exact() {
        // NOTE: `F = 0` along the solutions of `y' = P / Q` exactly when
        // `F_x Q + F_y P = 0`, which holds no sum in a denominator.
        for (p, q) in [
            ("0 - 2 x y - 1", "x^2 + 3 y^2"),
            ("0 - y cos(x) - 2 x exp(y)", "sin(x) + x^2 exp(y) - 1"),
            ("3 x^2 + y", "2 y - x"),
        ] {
            let slope = format!("({p}) / ({q})");
            let FirstOrderSolution::Implicit(relation) = solution(&slope) else {
                panic!("{slope} is exact");
            };
            assert!(relation.contains_symbol(&Symbol::new("C")), "{slope}");
            let along = Expr::Add(vec![
                Expr::Mul(vec![Expr::d(Symbol::new("x"), relation.clone()), expr(q)]),
                Expr::Mul(vec![Expr::d(Symbol::new("y"), relation), expr(p)]),
            ]);
            assert_eq!(rewrite(along), expr("0"), "{slope}");
        }
    }

    #[test]
    fn the_pfaffian_form_of_a_slope_reads_the_quotient_as_written() {
        let form = equation("(x + y) / (x - y)").pfaffian();
        let back = equation("x y").pfaffian().slope_form().unwrap();

        assert_eq!(rewrite(form.m), rewrite(expr("0 - x - y")));
        assert_eq!(rewrite(form.n), rewrite(expr("x - y")));
        assert_eq!(rewrite(back.slope), rewrite(expr("x y")));
    }

    #[test]
    #[should_panic(expected = "fresh symbol")]
    fn the_arbitrary_constant_cannot_be_a_coefficient_symbol_of_the_form() {
        pfaffian("C y", "x").solution(&Symbol::new("C"));
    }

    #[test]
    #[should_panic(expected = "fresh symbol")]
    fn the_arbitrary_constant_cannot_be_a_variable_of_the_equation() {
        equation("y").solution(&Symbol::new("x"));
    }
}
