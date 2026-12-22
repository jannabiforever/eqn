//! Ordinary differential equations written as expressions: an equation
//! between elementary expressions in which `D(y, x)` is the derivative
//! of the unknown function `y` of `x`. The equation is classified by
//! its order and by how the derivatives of `y` enter it, and handed to
//! the method that solves its class.
//!
//! # Mental model
//!
//! An equation `F(x, y, y', y'', ...) = 0` seen as an algebraic equation in
//! the symbols `y, y', y'', ...`, which are treated as independent: the
//! calculus is in how those symbols are related to each other, and the
//! classification is a question about the shape of `F` in them. The
//! solvers are a short list of classes, each with a method that is exact
//! on it, and a front door that finds the class and calls the method.
//!
//! # Why this shape
//!
//! Solving a differential equation is not one algorithm but a catalogue, and
//! a catalogue is honest only if it says what it did not cover. So the
//! answer is a [`DifferentialSolution`] and not a function: it records
//! whether the family is the whole solution set, only some of it, an implicit
//! relation, or nothing found. A caller never has to guess whether a missing
//! solution is a limit of the method or of the equation.
//!
//! The classes themselves live in the modules that solve them
//! ([`first_order`](crate::first_order), [`linear`](crate::linear)), each
//! usable on its own with the data it needs, so this module is only the
//! parser and the dispatcher. The arbitrary constants are fresh symbols
//! chosen not to collide with anything in the equation, so a solution can be
//! substituted back without capture.
//!
//! # Examples
//!
//! The order and the class are read off the equation as written. Forms that
//! are not solved are reported as unknown, not guessed:
//!
//! ```
//! use eqn_analysis::differential_equation::DifferentialEquation;
//!
//! let solve = |src: &str| {
//!     src.parse::<DifferentialEquation>()
//!         .unwrap()
//!         .solution()
//!         .to_string()
//! };
//!
//! // Separable, linear in `y`.
//! assert_eq!(solve("D(y, x) = x y"), "{C1*exp(1/2*x^2) : C1}");
//! // Homogeneous: through `u = y / x`.
//! assert_eq!(solve("D(y, x) = (x + y) / x"), "{C1*x + x*log(x) : C1}");
//! // Exact: the solutions are level curves of a potential, so the answer is
//! // a relation.
//! assert_eq!(
//!     solve("2 x y + (x^2 + 3 y^2) D(y, x) = 0"),
//!     "{-1*C1 + x^2*y + y^3 = 0 : C1}"
//! );
//! // Outside the classes.
//! assert_eq!(solve("D(y, x) = sin(y) + x"), "unknown");
//! ```
//!
//! A family that is not the whole solution set says so. A second-order
//! equation with variable coefficients is solved only as far as one
//! solution is found, which the trailing `...` records:
//!
//! ```
//! use eqn_analysis::differential_equation::{DifferentialEquation, DifferentialSolution};
//!
//! let equation: DifferentialEquation = "x^2 D(D(y, x), x) + x D(y, x) - y = 0".parse().unwrap();
//! assert!(matches!(
//!     equation.solution(),
//!     DifferentialSolution::Partial { .. }
//! ));
//! ```
//!
//! # See also
//!
//! [`DifferentialEquation`] and [`DifferentialSolution`] below,
//! [`FirstOrderEquation`] and [`LinearEquation`](crate::linear::LinearEquation)
//! for the data of a class, and `eqn_poly::constant_coefficients`,
//! `eqn_poly::ore` and `eqn_poly::kovacic` for the algebraic methods that the
//! linear classes reduce to.

use std::collections::BTreeSet;
use std::fmt;
use std::str::FromStr;

use eqn_algebra::field::fraction::FractionField;
use eqn_algebra::number::{QAdd, QMul};
use eqn_algebra::ring::SemiRing;
use eqn_core::rewriter::{Expression, Rewriter};
use eqn_core::solver::Equation;
use eqn_core::symbol::Symbol;
use eqn_parser::{Ast, FromAst, Grammar, ParseError, ToAst};
use eqn_poly::algebraic::AlgebraicNumbers;
use eqn_poly::constant_coefficients::ExponentialMonomial;
use eqn_poly::kovacic::LiouvillianSolution;
use eqn_poly::ore::{Differentiation, OrePolynomial};
use eqn_poly::univariate::UnivariateRing;

use crate::first_order::{FirstOrderEquation, FirstOrderSolution};
use crate::rewriter::ElementaryRewriter;
use crate::{Elementary, ElementaryExpr};

type Rationals = (QAdd, QMul);
type Expr = ElementaryExpr<Rationals>;
type Variable = Symbol<<Rationals as SemiRing>::Domain>;
type Operator = OrePolynomial<Differentiation<FractionField<UnivariateRing<Rationals>>>>;

/// An ordinary differential equation for an unknown function `y` of
/// `x`: an equation between expressions in which the symbol `y` stands
/// for the function, so `D(y, x)` is `y'` and `D(D(y, x), x)` is `y''`.
/// Every other symbol is a constant.
///
/// # Mental model
///
/// A left side and a right side in which the unknown is a symbol and its
/// derivatives are written `D(y, x)`, as on a blackboard, together with the
/// two names that say which symbol is the unknown and which the variable. The
/// names are read off the derivatives when the equation is parsed, so
/// `D(y, x) = x y` is an equation for `y` of `x` with no further setup.
///
/// # Why this shape
///
/// The equation is data, not a call. Classifying it (its order, whether it is
/// linear, separable, exact, ...) is a set of questions that a caller can
/// ask without solving, and a solver is one answer among several that could
/// be built from the same value.
///
/// # Examples
///
/// ```
/// use eqn_analysis::differential_equation::DifferentialEquation;
///
/// let equation: DifferentialEquation = "D(D(y, x), x) + 4 y = 0".parse().unwrap();
/// assert_eq!(equation.order(), Some(2));
/// assert_eq!(
///     equation.solution().to_string(),
///     "{C1*cos(2*x) + C2*sin(2*x) : C1, C2}"
/// );
/// ```
///
/// An equation with no derivative is not a differential equation, and the
/// parser refuses it:
///
/// ```
/// use eqn_analysis::differential_equation::DifferentialEquation;
///
/// assert!("y = x".parse::<DifferentialEquation>().is_err());
/// ```
///
/// # See also
///
/// [`DifferentialSolution`] for the answer,
/// [`Self::first_order`] and [`Self::operator`] for the class data that
/// the solvers take, and the crate documentation for how it fits the rest.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct DifferentialEquation {
    /// The independent variable `x`.
    pub independent: Variable,
    /// The unknown function `y`, written as a symbol.
    pub dependent: Variable,
    /// The equation, as written.
    pub equation: Equation<Expr>,
}

/// The solutions of a [`DifferentialEquation`], as a solver describes
/// them: functions of `x` with arbitrary constants, each a fresh symbol.
///
/// # Mental model
///
/// A set of functions described by a formula with free constants, labelled
/// with how much of the solution set the formula covers.
///
/// # Why this shape
///
/// Whether a family is complete is part of the answer. A method that finds
/// one solution of a second-order equation has found something true that a
/// caller who treats it as the general solution would misuse, and an implicit
/// family has no `y = ...` to substitute. Each case is a variant, so the
/// difference is matched on and not remembered.
///
/// # Examples
///
/// ```
/// use eqn_analysis::differential_equation::{DifferentialEquation, DifferentialSolution};
///
/// let solution = "D(y, x) = y"
///     .parse::<DifferentialEquation>()
///     .unwrap()
///     .solution();
/// let DifferentialSolution::General { value, parameters } = solution else {
///     panic!("an equation with constant coefficients has a general solution");
/// };
/// assert_eq!(parameters.len(), 1);
/// assert_eq!(value.to_string(), "C1*exp(x)");
/// ```
///
/// # See also
///
/// [`DifferentialEquation::solution`] for how one is produced.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum DifferentialSolution {
    /// Every solution: `y = value` as each of `parameters` ranges over
    /// the constants.
    General {
        /// The value of `y`, free of `y`.
        value: Expr,
        /// The arbitrary constants.
        parameters: Vec<Variable>,
    },
    /// Solutions, but not all of them: `y = value` solves the equation
    /// for every choice of `parameters`, and other solutions exist.
    Partial {
        /// The value of `y`, free of `y`.
        value: Expr,
        /// The arbitrary constants.
        parameters: Vec<Variable>,
    },
    /// The expression `relation` in `x` and `y` vanishes along every
    /// solution of a family, one member for each choice of `parameters`.
    ///
    /// NOTE: solutions outside the family, such as the constant
    /// solutions of a separable equation, are not described.
    Implicit {
        /// The expression that vanishes.
        relation: Expr,
        /// The arbitrary constants.
        parameters: Vec<Variable>,
    },
    /// The equation is of none of the supported types.
    Unknown,
}

// ================================================================================
// Derivatives of the unknown as symbols
// ================================================================================

/// The derivatives `y, y', y'', ...` of the unknown function as
/// symbols, independent of one another and of `x`: the coordinates in
/// which a differential equation is an equation between expressions.
struct Jets<'a> {
    independent: &'a Variable,
    dependent: &'a Variable,
    /// What the name of a derivative of positive order begins with.
    prefix: String,
}

impl<'a> Jets<'a> {
    /// The coordinates for `equation`, named apart from every symbol in
    /// it.
    fn of(equation: &'a DifferentialEquation) -> Self {
        let taken = equation.symbols();
        let mut prefix = format!("{}_", equation.dependent.name());
        while taken.iter().any(|s| s.name().starts_with(&prefix)) {
            prefix.push('_');
        }
        Self {
            independent: &equation.independent,
            dependent: &equation.dependent,
            prefix,
        }
    }

    /// The symbol of `y^{(order)}`.
    fn symbol(&self, order: usize) -> Variable {
        match order {
            0 => self.dependent.clone(),
            order => Symbol::new(format!("{}{order}", self.prefix)),
        }
    }

    /// The order of the derivative that `symbol` is, if it is one.
    fn order(&self, symbol: &Variable) -> Option<usize> {
        if symbol == self.dependent {
            return Some(0);
        }
        symbol.name().strip_prefix(&self.prefix)?.parse().ok()
    }

    /// The highest order of a derivative of `y` in `f`, with `y` itself
    /// of order zero; `None` when `f` is free of them all.
    fn highest(&self, f: &Expr) -> Option<usize> {
        f.free_symbols()
            .into_iter()
            .filter_map(|s| self.order(s))
            .max()
    }

    /// The derivative along `x` of an expression in the coordinates:
    /// `\partial_x f + \sum_k y^{(k + 1)} \partial_{y^{(k)}} f`.
    fn total_derivative(&self, f: Expr) -> Expr {
        let mut terms = vec![Expr::d(self.independent.clone(), f.clone())];
        for order in 0..self.highest(&f).map_or(0, |highest| highest + 1) {
            terms.push(Expr::Mul(vec![
                Expr::d(self.symbol(order), f.clone()),
                Expr::Symbol(self.symbol(order + 1)),
            ]));
        }
        ElementaryRewriter::new().rewritten_expr(Expr::Add(terms))
    }

    /// `f` in the coordinates, with every derivative along `x`
    /// evaluated. `None` when `f` differentiates or integrates with
    /// respect to `y`, or integrates an expression that holds `y`.
    fn lowered(&self, f: &Expr) -> Option<Expr> {
        let lowered = |v: &[Expr]| {
            v.iter()
                .map(|u| self.lowered(u))
                .collect::<Option<Vec<_>>>()
        };
        Some(match f {
            Expr::Const(_) | Expr::Symbol(_) => f.clone(),
            Expr::Neg(inner) => Expr::Neg(Box::new(self.lowered(inner)?)),
            Expr::Add(terms) => Expr::Add(lowered(terms)?),
            Expr::Mul(factors) => Expr::Mul(lowered(factors)?),
            Expr::Pow { base, exponent } => Expr::Pow {
                base: Box::new(self.lowered(base)?),
                exponent: *exponent,
            },
            Expr::Fn(kind, argument) => Expr::elementary(*kind, self.lowered(argument)?),
            Expr::D { wrt, .. } | Expr::Integral { wrt, .. } if wrt == self.dependent => {
                return None;
            }
            Expr::D { wrt, inner } if wrt == self.independent => {
                self.total_derivative(self.lowered(inner)?)
            }
            // NOTE: `y` is a function of `x` alone, so its derivatives
            // are constants in every other variable.
            Expr::D { wrt, inner } => Expr::d(wrt.clone(), self.lowered(inner)?),
            Expr::Integral { wrt, inner } => {
                let inner = self.lowered(inner)?;
                if self.highest(&inner).is_some() {
                    return None;
                }
                Expr::integral(wrt.clone(), inner)
            }
        })
    }
}

// ================================================================================
// Reading and classifying
// ================================================================================

impl DifferentialEquation {
    /// The differential equation `equation` in the variable
    /// `independent` for the unknown `dependent`.
    pub fn new(independent: Variable, dependent: Variable, equation: Equation<Expr>) -> Self {
        Self {
            independent,
            dependent,
            equation,
        }
    }

    /// The two sides of the equation.
    fn sides(&self) -> [&Expr; 2] {
        [&self.equation.lhs, &self.equation.rhs]
    }

    /// Every symbol the equation mentions, the variables of its
    /// derivatives and integrals among them.
    fn symbols(&self) -> BTreeSet<&Variable> {
        let nodes = || {
            self.sides()
                .into_iter()
                .flat_map(|side| std::iter::once(side).chain(side.descendants()))
        };
        nodes()
            .filter_map(|node| match node {
                Expr::Symbol(s) => Some(s),
                Expr::D { wrt, .. } | Expr::Integral { wrt, .. } => Some(wrt),
                _ => None,
            })
            .chain([&self.independent, &self.dependent])
            .collect()
    }

    /// `count` symbols `C1, C2, ...` that the equation does not mention,
    /// to name the arbitrary constants of a solution with.
    fn fresh_parameters(&self, count: usize) -> Vec<Variable> {
        let taken = self.symbols();
        (1..)
            .map(|index| Symbol::new(format!("C{index}")))
            .filter(|candidate| !taken.contains(candidate))
            .take(count)
            .collect()
    }

    /// The difference of the two sides in the coordinates `jets`, in
    /// normal form; `None` when a side cannot be lowered.
    fn residual(&self, jets: &Jets) -> Option<Expr> {
        let [lhs, rhs] = self.sides().map(|side| jets.lowered(side));
        Some(ElementaryRewriter::new().rewritten_expr(lhs? - rhs?))
    }

    /// The order of the highest derivative of `y` left in the equation
    /// once its derivatives are evaluated and its two sides compared;
    /// zero when none is left. `None` when the equation differentiates
    /// or integrates with respect to `y`, or integrates `y`.
    pub fn order(&self) -> Option<usize> {
        let jets = Jets::of(self);
        Some(jets.highest(&self.residual(&jets)?).unwrap_or(0))
    }

    /// The coefficients `a_0, ..., a_n` and the right-hand side `g`, all
    /// free of `y`, with the equation equivalent to
    /// `a_0 y + a_1 y' + ... + a_n y^{(n)} = g` for its order `n`, when
    /// the equation is linear.
    pub fn linear_coefficients(&self) -> Option<(Vec<Expr>, Expr)> {
        let jets = Jets::of(self);
        let residual = self.residual(&jets)?;
        let rewriter = ElementaryRewriter::new();
        let free = |f: Expr| jets.highest(&f).is_none().then_some(f);

        let coefficients = (0..=jets.highest(&residual).unwrap_or(0))
            .map(|order| {
                free(rewriter.rewritten_expr(Expr::d(jets.symbol(order), residual.clone())))
            })
            .collect::<Option<Vec<_>>>()?;
        let combination = coefficients
            .iter()
            .enumerate()
            .map(|(order, a)| a.clone() * Expr::Symbol(jets.symbol(order)))
            .collect();
        let rest = free(rewriter.rewritten_expr(residual - Expr::Add(combination)))?;
        Some((coefficients, rewriter.rewritten_expr(-rest)))
    }

    /// The operator `L = a_0 + a_1 \partial + ... + a_n \partial^n` with
    /// the equation equivalent to `L \cdot y = 0`, when the equation is
    /// linear and homogeneous and its coefficients are rational
    /// functions of `x` over the rationals.
    pub fn operator(&self) -> Option<Operator> {
        let (coefficients, rhs) = self.linear_coefficients()?;
        if rhs != Expr::Const(Rationals::zero()) {
            return None;
        }
        coefficients
            .iter()
            .map(|a| a.as_rational_function(&self.independent))
            .collect::<Option<Vec<_>>>()
            .map(OrePolynomial::new)
    }

    /// The equation as `y' = f(x, y)`, when it is of order one and
    /// `y'` enters it linearly.
    ///
    /// NOTE: when one side is `y'` alone the other is taken as the
    /// slope as written; otherwise the slope is a quotient of the parts
    /// of the equation in normal form. The solvers of
    /// [`FirstOrderEquation`] read products off the slope as written.
    pub fn first_order(&self) -> Option<FirstOrderEquation> {
        let jets = Jets::of(self);
        let [lhs, rhs] = self.sides().map(|side| jets.lowered(side));
        let (lhs, rhs) = (lhs?, rhs?);
        let slope = Expr::Symbol(jets.symbol(1));
        let equation =
            |f: Expr| FirstOrderEquation::new(self.independent.clone(), self.dependent.clone(), f);

        for (side, other) in [(&lhs, &rhs), (&rhs, &lhs)] {
            if *side == slope && jets.highest(other).is_none_or(|order| order == 0) {
                return Some(equation(other.clone()));
            }
        }
        let rewriter = ElementaryRewriter::new();
        let residual = rewriter.rewritten_expr(lhs - rhs);
        if jets.highest(&residual) != Some(1) {
            return None;
        }
        let zero = Expr::Const(Rationals::zero());
        let leading = rewriter.rewritten_expr(Expr::d(jets.symbol(1), residual.clone()));
        if leading == zero || jets.highest(&leading) == Some(1) {
            return None;
        }
        let rest = rewriter.rewritten_expr(residual.substituted(jets.symbol(1), &zero));
        Some(equation(-rest / leading))
    }
}

/// The unknown and the variable are read off the derivatives: the
/// equation must hold `D(y, x)` for exactly one pair of distinct
/// symbols `y` and `x`.
impl TryFrom<Equation<Expr>> for DifferentialEquation {
    type Error = ParseError;

    fn try_from(equation: Equation<Expr>) -> Result<Self, Self::Error> {
        let named: BTreeSet<(Variable, Variable)> = [&equation.lhs, &equation.rhs]
            .into_iter()
            .flat_map(|side| std::iter::once(side).chain(side.descendants()))
            .filter_map(|node| match node {
                Expr::D { wrt, inner } => {
                    let unknown = inner.as_symbol().filter(|y| *y != wrt)?;
                    Some((unknown.clone(), wrt.clone()))
                }
                _ => None,
            })
            .collect();
        let mut named = named.into_iter();
        match (named.next(), named.next()) {
            (Some((y, x)), None) => Ok(Self::new(x, y, equation)),
            (None, _) => Err(ParseError::new(
                "a differential equation names its unknown in a derivative `D(y, x)`",
            )),
            (Some((y, x)), Some((z, t))) => Err(ParseError::new(format!(
                "`D({y}, {x})` and `D({z}, {t})` name more than one unknown function or variable"
            ))),
        }
    }
}

/// An equation in the syntax of [`Equation`] between elementary
/// expressions, with the unknown and the variable read off its
/// derivatives.
impl FromAst for DifferentialEquation {
    fn grammar() -> anyhow::Result<Grammar> {
        Equation::<Expr>::grammar()
    }

    fn from_ast(ast: Ast) -> Result<Self, ParseError> {
        Equation::from_ast(ast).and_then(Self::try_from)
    }
}

impl FromStr for DifferentialEquation {
    type Err = anyhow::Error;

    fn from_str(s: &str) -> Result<Self, Self::Err> {
        Self::parse(s)
    }
}

/// The equation, in the syntax [`FromStr`] reads.
impl fmt::Display for DifferentialEquation {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.equation.fmt(f)
    }
}

// ================================================================================
// Solving
// ================================================================================

impl DifferentialEquation {
    /// The real solutions `x^j e^{a x} \cos(b x)` and
    /// `x^j e^{a x} \sin(b x)` that the exponential monomial with the
    /// rate `a + b i` and its conjugate span, when `a` and `b` are
    /// rational: one function for a real rate, two for a rate in the
    /// upper half plane, and none for its conjugate.
    fn real_solutions(&self, monomial: &ExponentialMonomial<AlgebraicNumbers>) -> Vec<Expr> {
        let rate = &monomial.rate;
        let (Some(a), Some(b)) = (rate.real().as_rational(), rate.imaginary().as_rational()) else {
            return Vec::new();
        };
        let x = || Expr::Symbol(self.independent.clone());
        // NOTE: degrees are orders of differential operators, far below
        // `isize::MAX`.
        let envelope = x().pow(monomial.degree as isize)
            * Expr::elementary(Elementary::Exp, Expr::Const(a) * x());
        let wave = |kind| Expr::elementary(kind, Expr::Const(b.clone()) * x());
        match rate.imaginary().sign() {
            std::cmp::Ordering::Equal => vec![envelope],
            std::cmp::Ordering::Greater => vec![
                envelope.clone() * wave(Elementary::Cos),
                envelope * wave(Elementary::Sin),
            ],
            std::cmp::Ordering::Less => Vec::new(),
        }
    }

    /// Linearly independent solutions of `operator \cdot y = 0`, as far
    /// as the solvers for its class find them in closed form:
    ///
    /// - constant coefficients: `x^j e^{r x}` for the rational roots `r` of the
    ///   characteristic polynomial, and the real forms of its complex roots
    ///   with rational real and imaginary parts;
    /// - otherwise the polynomial solutions, and for an operator of order two
    ///   with none of them a solution `\exp \int u` with `u` rational.
    fn basis(&self, operator: &Operator) -> Vec<Expr> {
        let x = &self.independent;
        if let Some(rational) = operator.exponential_solutions() {
            if rational.is_complete() {
                return rational
                    .basis
                    .iter()
                    .map(|monomial| Expr::exponential_monomial(monomial, x))
                    .collect();
            }
            return operator
                .algebraic_exponential_solutions()
                .map(|algebraic| algebraic.basis)
                .unwrap_or_default()
                .iter()
                .flat_map(|monomial| self.real_solutions(monomial))
                .collect();
        }
        let polynomials: Vec<Expr> = operator
            .polynomial_solutions()
            .unwrap_or_default()
            .iter()
            .map(|p| Expr::of_polynomial(p, x))
            .collect();
        if !polynomials.is_empty() || operator.order() != Some(2) {
            return polynomials;
        }
        match operator.liouvillian_solution() {
            LiouvillianSolution::Exponential(u) => vec![Expr::exponential_of_integral(&u, x)],
            _ => Vec::new(),
        }
    }

    /// The solutions of the equation, each arbitrary constant a symbol
    /// `C1, C2, ...` that the equation does not mention:
    ///
    /// - order one, with `y'` entering linearly: whatever
    ///   [`FirstOrderEquation::solution`] finds for `y' = f(x, y)`;
    /// - higher order, linear and homogeneous with rational functions of `x` as
    ///   coefficients: the combinations of the solutions found by the
    ///   characteristic polynomial when the coefficients are constants, and
    ///   otherwise of the polynomial solutions or, at order two, of a solution
    ///   `\exp \int u` with `u` rational. They are all the solutions when as
    ///   many independent ones are found as the order.
    pub fn solution(&self) -> DifferentialSolution {
        match self.order() {
            Some(1) => self.first_order_solution(),
            Some(order) if order > 1 => self.linear_solution(order),
            _ => DifferentialSolution::Unknown,
        }
    }

    /// The solution of an equation of order one.
    fn first_order_solution(&self) -> DifferentialSolution {
        let Some(equation) = self.first_order() else {
            return DifferentialSolution::Unknown;
        };
        let parameters = self.fresh_parameters(1);
        match equation.solution(&parameters[0]) {
            FirstOrderSolution::Explicit(value) => {
                DifferentialSolution::General { value, parameters }
            }
            FirstOrderSolution::Implicit(relation) => DifferentialSolution::Implicit {
                relation,
                parameters,
            },
            FirstOrderSolution::Unknown => DifferentialSolution::Unknown,
        }
    }

    /// The solution of a linear homogeneous equation of the given order.
    fn linear_solution(&self, order: usize) -> DifferentialSolution {
        let basis = self
            .operator()
            .map(|operator| self.basis(&operator))
            .unwrap_or_default();
        if basis.is_empty() {
            return DifferentialSolution::Unknown;
        }
        let complete = basis.len() == order;
        let parameters = self.fresh_parameters(basis.len());
        let combination = parameters
            .iter()
            .cloned()
            .zip(basis)
            .map(|(constant, solution)| Expr::Symbol(constant) * solution)
            .collect();
        let value = ElementaryRewriter::new().rewritten_expr(Expr::Add(combination));
        match complete {
            true => DifferentialSolution::General { value, parameters },
            false => DifferentialSolution::Partial { value, parameters },
        }
    }
}

/// The set in braces, as [`eqn_core::solver::SystemSolutionSet`] writes
/// a family: `{value : C1, C2}` for the general solution with the
/// constants `C1` and `C2`, `{value : C1, ...}` when other solutions
/// exist, `{relation = 0 : C1}` for an implicit family, and `unknown`.
impl fmt::Display for DifferentialSolution {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let (body, parameters, more) = match self {
            Self::General { value, parameters } => (value, parameters, ""),
            Self::Partial { value, parameters } => (value, parameters, ", ..."),
            Self::Implicit {
                relation,
                parameters,
            } => (relation, parameters, ""),
            Self::Unknown => return f.write_str("unknown"),
        };
        f.write_str("{")?;
        body.write_source(f)?;
        if matches!(self, Self::Implicit { .. }) {
            f.write_str(" = 0")?;
        }
        for (index, parameter) in parameters.iter().enumerate() {
            f.write_str(if index > 0 { ", " } else { " : " })?;
            parameter.fmt(f)?;
        }
        write!(f, "{more}}}")
    }
}

#[cfg(test)]
mod tests {
    use eqn_poly::Polynomial;
    use eqn_poly::univariate::Univariate;

    use super::*;

    fn expr(src: &str) -> Expr {
        src.parse().unwrap()
    }

    fn rewrite(e: Expr) -> Expr {
        ElementaryRewriter::new().rewritten_expr(e)
    }

    fn symbol(name: &str) -> Variable {
        Symbol::new(name)
    }

    fn equation(src: &str) -> DifferentialEquation {
        src.parse().unwrap()
    }

    /// The equation `src` for the unknown `y` of `x`, whatever its
    /// derivatives name.
    fn equation_in_x_and_y(src: &str) -> DifferentialEquation {
        DifferentialEquation::new(symbol("x"), symbol("y"), src.parse().unwrap())
    }

    fn error(src: &str) -> ParseError {
        src.parse::<DifferentialEquation>()
            .unwrap_err()
            .downcast()
            .unwrap()
    }

    /// The difference of the two sides along `y = value`.
    fn defect(equation: &DifferentialEquation, value: &Expr) -> Expr {
        let Equation { lhs, rhs } = equation
            .equation
            .clone()
            .substituted(equation.dependent.clone(), value);
        rewrite(lhs - rhs)
    }

    #[test]
    fn the_unknown_and_the_variable_are_read_off_the_derivatives() {
        let oscillator = equation("D(D(u, t), t) + 4 u = 0");

        assert_eq!(oscillator.dependent, symbol("u"));
        assert_eq!(oscillator.independent, symbol("t"));
        assert_eq!(
            oscillator.equation,
            "D(D(u, t), t) + 4 u = 0".parse().unwrap()
        );
        assert_eq!(
            oscillator
                .to_string()
                .parse::<DifferentialEquation>()
                .unwrap(),
            oscillator
        );
    }

    #[test]
    fn an_equation_that_does_not_name_exactly_one_unknown_is_not_read() {
        assert_eq!(
            error("y = x"),
            ParseError::new("a differential equation names its unknown in a derivative `D(y, x)`")
        );
        assert_eq!(error("D(x y, x) = 2 x"), error("y = x"));
        assert_eq!(error("D(x, x) = y"), error("y = x"));
        assert_eq!(
            error("D(y, x) + D(z, x) = 0"),
            ParseError::new(
                "`D(y, x)` and `D(z, x)` name more than one unknown function or variable"
            )
        );
        assert_eq!(
            error("D(y, x) = D(y, t)"),
            ParseError::new(
                "`D(y, t)` and `D(y, x)` name more than one unknown function or variable"
            )
        );
        assert_eq!(
            error("D(y, x)"),
            ParseError::new("an equation needs `=` between its two sides")
        );
    }

    #[test]
    fn the_order_is_that_of_the_highest_derivative_left_after_evaluation() {
        assert_eq!(equation("D(y, x) = 3 y").order(), Some(1));
        assert_eq!(equation("D(x D(y, x), x) = 0").order(), Some(2));
        assert_eq!(
            equation("D(D(y, x), x) + D(y, x) = D(D(y, x), x) + y").order(),
            Some(1)
        );
        assert_eq!(
            equation_in_x_and_y("D(D(D(y^2, x), x), x) = y").order(),
            Some(3)
        );
        assert_eq!(equation_in_x_and_y("y^2 = x").order(), Some(0));
        assert_eq!(equation("D(y, x) = D(y, y)").order(), None);
        assert_eq!(equation("D(y, x) = Int(y, x)").order(), None);
        assert_eq!(equation("D(y, x) = Int(x, y)").order(), None);
    }

    #[test]
    fn a_derivative_of_the_unknown_in_another_variable_vanishes() {
        assert_eq!(
            equation_in_x_and_y("D(D(y, x), x) + D(y, z) = y").linear_coefficients(),
            equation("D(D(y, x), x) = y").linear_coefficients()
        );
    }

    #[test]
    fn the_linear_coefficients_rebuild_the_equation() {
        let (coefficients, rhs) = equation("x^2 D(D(y, x), x) + 2 y = 2 x D(y, x) + sin(x)")
            .linear_coefficients()
            .unwrap();

        assert_eq!(
            coefficients,
            ["2", "0 - 2 x", "x^2"].map(|a| rewrite(expr(a)))
        );
        assert_eq!(rhs, expr("sin(x)"));
    }

    #[test]
    fn the_derivative_of_a_product_with_the_unknown_follows_the_product_rule() {
        let (coefficients, rhs) = equation_in_x_and_y("D(x y, x) = 2 x")
            .linear_coefficients()
            .unwrap();

        assert_eq!(coefficients, ["1", "x"].map(expr));
        assert_eq!(rhs, rewrite(expr("2 x")));
    }

    #[test]
    fn a_symbol_named_like_a_derivative_is_a_constant() {
        let (coefficients, rhs) = equation("D(D(y, x), x) = y_1 D(y, x) + y_2")
            .linear_coefficients()
            .unwrap();

        assert_eq!(
            coefficients,
            ["0", "0 - y_1", "1"].map(|a| rewrite(expr(a)))
        );
        assert_eq!(rhs, expr("y_2"));
    }

    #[test]
    fn an_equation_that_is_not_linear_has_no_linear_coefficients() {
        for src in [
            "D(y, x)^2 = y",
            "D(D(y, x), x) = sin(y)",
            "y D(D(y, x), x) = 1",
            "D(y, x) = D(y, y)",
        ] {
            assert_eq!(equation(src).linear_coefficients(), None, "{src}");
        }
    }

    #[test]
    fn the_operator_of_an_equation_with_constant_coefficients_has_its_characteristic_polynomial() {
        let characteristic = equation("D(D(y, x), x) + 2 y = 3 D(y, x)")
            .operator()
            .unwrap()
            .characteristic();
        let expected = "x^2 - 3 x + 2".parse::<Polynomial<Rationals>>().unwrap();

        assert_eq!(characteristic, Univariate::try_from(expected).ok());
    }

    #[test]
    fn only_a_homogeneous_equation_over_the_rational_functions_has_an_operator() {
        assert!(
            equation("x D(D(y, x), x) + y / (x + 1) = 0")
                .operator()
                .is_some()
        );
        assert_eq!(equation("D(D(y, x), x) + y = x").operator(), None);
        assert_eq!(equation("D(D(y, x), x) = a y").operator(), None);
        assert_eq!(equation("D(D(y, x), x) = sin(x) y").operator(), None);
    }

    #[test]
    fn the_general_solution_of_a_linear_equation_satisfies_it() {
        for src in [
            "D(D(y, x), x) - 3 D(y, x) + 2 y = 0",
            "D(D(y, x), x) = 2 D(y, x) - y",
            "D(D(y, x), x) + D(y, x) = 0",
            "D(D(y, x), x) + y = 0",
            "D(D(y, x), x) - 2 D(y, x) + 5 y = 0",
            "D(D(D(y, x), x), x) = 0",
            "D(D(D(y, x), x), x) + 4 D(y, x) = 0",
            "D(D(D(D(y, x), x), x), x) + 2 D(D(y, x), x) + y = 0",
            "x^2 D(D(y, x), x) - 2 x D(y, x) + 2 y = 0",
            "D(D(u, t), t) + u / 4 = 0",
        ] {
            let equation = equation(src);
            let DifferentialSolution::General { value, parameters } = equation.solution() else {
                panic!("{src} is solved completely");
            };
            assert_eq!(Some(parameters.len()), equation.order(), "{src}");
            assert!(!value.contains_symbol(&equation.dependent), "{src}");
            for parameter in &parameters {
                assert!(value.contains_symbol(parameter), "{src}");
            }
            assert_eq!(defect(&equation, &value), expr("0"), "{src}");
        }
    }

    #[test]
    fn the_harmonic_oscillator_is_solved_by_the_cosine_and_the_sine() {
        assert_eq!(
            equation("D(D(y, x), x) + 4 y = 0").solution(),
            DifferentialSolution::General {
                value: rewrite(expr("C1 cos(2 x) + C2 sin(2 x)")),
                parameters: vec![symbol("C1"), symbol("C2")],
            }
        );
    }

    #[test]
    fn a_double_characteristic_root_gives_the_exponential_and_x_times_it() {
        assert_eq!(
            equation("D(D(y, x), x) - 4 D(y, x) + 4 y = 0").solution(),
            DifferentialSolution::General {
                value: rewrite(expr("C1 exp(2 x) + C2 x exp(2 x)")),
                parameters: vec![symbol("C1"), symbol("C2")],
            }
        );
    }

    #[test]
    fn a_partial_solution_satisfies_the_equation_with_fewer_constants_than_its_order() {
        for src in [
            "D(D(D(y, x), x), x) - D(D(y, x), x) - 2 D(y, x) + 2 y = 0",
            "(D(D(y, x), x) - 2 y) + (D(D(D(D(y, x), x), x), x) - 2 D(D(y, x), x)) = 0",
            "x^2 D(D(y, x), x) - 2 y = 0",
            "(x - 1) D(D(y, x), x) - x D(y, x) + y = 0",
            "D(D(y, x), x) = (x^2 + 1) y",
            "D(x D(y, x), x) = 0",
        ] {
            let equation = equation(src);
            let DifferentialSolution::Partial { value, parameters } = equation.solution() else {
                panic!("{src} is solved in part");
            };
            assert!(!parameters.is_empty(), "{src}");
            assert!(Some(parameters.len()) < equation.order(), "{src}");
            for parameter in &parameters {
                assert!(value.contains_symbol(parameter), "{src}");
            }
            assert_eq!(defect(&equation, &value), expr("0"), "{src}");
        }
    }

    #[test]
    fn a_solution_with_a_rational_logarithmic_derivative_is_found_at_order_two() {
        assert_eq!(
            equation("D(D(y, x), x) = (x^2 + 1) y").solution(),
            DifferentialSolution::Partial {
                value: rewrite(expr("C1 exp(x^2 / 2)")),
                parameters: vec![symbol("C1")],
            }
        );
    }

    #[test]
    fn the_general_solution_of_a_linear_equation_of_order_one_satisfies_it() {
        for src in [
            "D(y, x) = 3 y",
            "D(y, x) - 2 y = x",
            "x D(y, x) = y + x^2",
            "D(y, x) / y = x",
            "D(x y, x) = 2 x",
            "D(y, x) = sin(x) y + cos(x)",
        ] {
            let equation = equation_in_x_and_y(src);
            let DifferentialSolution::General { value, parameters } = equation.solution() else {
                panic!("{src} is linear of order one");
            };
            assert_eq!(parameters, [symbol("C1")], "{src}");
            assert!(value.contains_symbol(&symbol("C1")), "{src}");
            assert!(!value.contains_symbol(&symbol("y")), "{src}");
            assert_eq!(defect(&equation, &value), expr("0"), "{src}");
        }
    }

    #[test]
    fn an_implicit_family_is_constant_along_the_flow() {
        // NOTE: `F(x, y) = 0` along solutions of `y' = f` exactly when
        // `F_x + F_y f = 0`.
        for src in [
            "D(y, x) = x y^2",
            "y D(y, x) = x",
            "D(y, x) = exp(x) exp(y)",
            "cos(y) D(y, x) = sin(x)",
            "D(y, x) - y = x y^3",
        ] {
            let equation = equation(src);
            let DifferentialSolution::Implicit {
                relation,
                parameters,
            } = equation.solution()
            else {
                panic!("{src} has an implicit solution");
            };
            assert_eq!(parameters, [symbol("C1")], "{src}");
            assert!(relation.contains_symbol(&symbol("C1")), "{src}");
            let slope = equation.first_order().unwrap().slope;
            let along =
                Expr::d(symbol("x"), relation.clone()) + Expr::d(symbol("y"), relation) * slope;
            assert_eq!(rewrite(along), expr("0"), "{src}");
        }
    }

    #[test]
    fn the_slope_is_the_other_side_as_written_when_one_side_is_the_derivative() {
        let written = FirstOrderEquation::new(symbol("x"), symbol("y"), expr("x * (y^2 + 1)"));

        assert_eq!(
            equation("D(y, x) = x * (y^2 + 1)").first_order(),
            Some(written.clone())
        );
        assert_eq!(
            equation("x * (y^2 + 1) = D(y, x)").first_order(),
            Some(written)
        );
        assert!(matches!(
            equation("D(y, x) = x * (y^2 + 1)").solution(),
            DifferentialSolution::Implicit { .. }
        ));
        assert_eq!(
            equation("D(y, x) = x y^2 + x").solution(),
            DifferentialSolution::Unknown
        );
    }

    #[test]
    fn the_slope_of_an_equation_linear_in_the_derivative_is_isolated() {
        let slope = |src: &str| rewrite(equation(src).first_order().unwrap().slope);

        assert_eq!(slope("x D(y, x) = y^2"), rewrite(expr("y^2 / x")));
        assert_eq!(slope("D(y, x) + y = x + 2 D(y, x)"), rewrite(expr("y - x")));
        assert_eq!(equation("D(y, x)^2 = y").first_order(), None);
        assert_eq!(equation("D(D(y, x), x) = y").first_order(), None);
        assert_eq!(equation("D(y, x) = D(y, x)").first_order(), None);
    }

    #[test]
    fn an_equation_outside_the_supported_classes_is_unknown() {
        for src in [
            "D(y, x)^2 = y",
            "D(y, x) = sin(x y)",
            "D(D(y, x), x) + y = x",
            "D(D(y, x), x) = sin(y)",
            "D(D(y, x), x) - 2 y = 0",
            "D(D(y, x), x) = x y",
            "D(D(y, x), x) = a y",
            "D(y, x) = D(y, y)",
            "D(y, x) = D(y, x)",
        ] {
            assert_eq!(
                equation(src).solution(),
                DifferentialSolution::Unknown,
                "{src}"
            );
        }
        assert_eq!(
            equation_in_x_and_y("y = x").solution(),
            DifferentialSolution::Unknown
        );
    }

    #[test]
    fn the_arbitrary_constants_are_symbols_the_equation_does_not_mention() {
        let parameters = |src: &str| match equation(src).solution() {
            DifferentialSolution::General { parameters, .. } => parameters,
            other => panic!("{src} is solved completely, found {other}"),
        };

        assert_eq!(parameters("D(y, x) = C1 y"), [symbol("C2")]);
        assert_eq!(
            parameters("D(D(C2, x), x) = C2"),
            [symbol("C1"), symbol("C3")]
        );
        assert_eq!(
            parameters("D(D(y, C1), C1) = y"),
            [symbol("C2"), symbol("C3")]
        );
    }

    #[test]
    fn a_solution_prints_as_a_family_with_its_constants() {
        let printed = |src: &str| equation(src).solution().to_string();

        assert_eq!(
            printed("D(D(y, x), x) - 3 D(y, x) + 2 y = 0"),
            "{C1*exp(x) + C2*exp(2*x) : C1, C2}"
        );
        assert_eq!(
            printed("D(D(y, x), x) + y = 0"),
            "{C1*cos(x) + C2*sin(x) : C1, C2}"
        );
        assert_eq!(printed("x^2 D(D(y, x), x) - 2 y = 0"), "{C1*x^2 : C1, ...}");
        assert_eq!(
            printed("D(y, x) = x y^2"),
            "{-1*C1 + -1/2*x^2 + -1/y = 0 : C1}"
        );
        assert_eq!(printed("D(D(y, x), x) = x y"), "unknown");
    }
}
