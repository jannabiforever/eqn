use std::collections::BTreeSet;
use std::str::FromStr;

use eqn_parser::{Assoc, Ast, FromAst, Grammar, ParseError, Role, ToAst};

use crate::rewriter::{ExprDom, Expression};
use crate::symbol::Symbol;

/// The proposition `lhs = rhs` between two expressions over one set. Which
/// symbol is the unknown is chosen when the equation is solved; every other
/// symbol is a parameter.
// NOTE: std derive, because derive_where refuses a bound on the bare type
// parameter and these bounds are exactly what std derive adds.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Equation<E: Expression> {
    /// The left-hand side.
    pub lhs: E,
    /// The right-hand side.
    pub rhs: E,
}

impl<E: Expression> Equation<E> {
    /// The equation `lhs = rhs`.
    pub fn new(lhs: E, rhs: E) -> Self {
        Self { lhs, rhs }
    }

    /// Replaces `sym` by `expr` on both sides.
    pub fn substitute(&mut self, sym: Symbol<ExprDom<E>>, expr: &E) {
        self.lhs.substitute(sym.clone(), expr);
        self.rhs.substitute(sym, expr);
    }

    /// The equation with `sym` replaced by `expr` on both sides.
    pub fn substituted(mut self, sym: Symbol<ExprDom<E>>, expr: &E) -> Self {
        self.substitute(sym, expr);
        self
    }

    /// The values of `unknown` that satisfy the equation, as `solver`
    /// describes them.
    pub fn solve_for<S>(self, unknown: &Symbol<ExprDom<E>>, solver: &S) -> SolutionSet<E>
    where
        S: Solver<Expr = E>,
    {
        solver.solve(self, unknown)
    }

    fn has_equals_sign(ast: &Ast) -> bool {
        match ast {
            Ast::Number(_) | Ast::Ident(_) => false,
            Ast::Call(_, args) => args.iter().any(Self::has_equals_sign),
            Ast::Group(inner) | Ast::Prefix(_, inner) | Ast::Postfix(_, inner) => {
                Self::has_equals_sign(inner)
            }
            Ast::Infix(op, lhs, rhs) => {
                op == "=" || Self::has_equals_sign(lhs) || Self::has_equals_sign(rhs)
            }
        }
    }
}

impl<E: Expression> Equation<E> {
    /// `E`'s grammar with `=` below every operator of it.
    fn with_equals_sign(grammar: Grammar) -> anyhow::Result<Grammar> {
        grammar
            .infix("=", 0, Assoc::Left)?
            .role("=", Role::Equation)
    }
}

/// `lhs = rhs`.
impl<E: Expression + ToAst> ToAst for Equation<E> {
    fn notation() -> anyhow::Result<Grammar> {
        Self::with_equals_sign(E::notation()?)
    }

    fn to_ast(&self) -> Ast {
        Ast::infix("=", self.lhs.to_ast(), self.rhs.to_ast())
    }
}

/// `lhs = rhs`, in the syntax [`FromStr`] reads.
impl<E: Expression + ToAst> std::fmt::Display for Equation<E> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.write_source(f)
    }
}

/// A subset of the domain, as a solver describes it. For an equation with
/// unknown `x`, a solver returns the set `{x : lhs = rhs}` exactly, as a
/// function of the other symbols. It may describe that set coarsely, never
/// wrongly.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum SolutionSet<E: Expression> {
    /// The values of the listed expressions and nothing else, each listed
    /// once. Empty when nothing solves the equation.
    Finite(Vec<E>),
    /// Every element of the domain.
    All,
    /// The set `{x : lhs = rhs}` of an equation equivalent to the input,
    /// when the solver can say no more about it.
    Condition(Equation<E>),
}

/// The set in braces: `{a, b}` for the listed values, `{}` when there are
/// none, `all` for the whole domain, and `{lhs = rhs}` for a condition.
impl<E: Expression + ToAst> std::fmt::Display for SolutionSet<E> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Finite(values) => {
                f.write_str("{")?;
                for (index, value) in values.iter().enumerate() {
                    if index > 0 {
                        f.write_str(", ")?;
                    }
                    value.write_source(f)?;
                }
                f.write_str("}")
            }
            Self::All => f.write_str("all"),
            Self::Condition(equation) => write!(f, "{{{equation}}}"),
        }
    }
}

/// A method of solving an equation for one unknown, the counterpart of
/// [`Rewriter`](crate::rewriter::Rewriter).
///
/// # Mental model
///
/// A solver is a theorem about one class of equations: "for every equation
/// of this shape over a structure with these laws, the solutions are
/// exactly these". Calling it is instantiating the theorem. It returns a
/// [`SolutionSet`] and never a bare value, because an equation may have
/// none, one, several or all elements as solutions, and the answer type
/// has to say which.
///
/// # Why this shape
///
/// Whether `x + y - x = 3` has the answer `y = 3` depends on commutativity.
/// A solver written for a specific structure uses facts like that one and
/// is only offered where they hold, so a result is correct for the
/// structure it was asked about rather than for the integers it was tested
/// on.
///
/// The result is allowed to be coarse and forbidden to be wrong
/// ([`SolutionSet::Condition`]). A solver that cannot finish says what is
/// left to decide instead of guessing, which is what lets a caller chain
/// solvers and still trust each step.
///
/// # Examples
///
/// See `eqn_algebra::group::solver` for the commutative/non-commutative
/// split above, and `eqn_poly::solver` for polynomial equations.
///
/// # See also
///
/// [`Equation::solve_for`] to run one, and [`System`] for several
/// equations at once.
pub trait Solver {
    /// The kind of expression the equations it solves are written in.
    type Expr: Expression;

    /// The set of values of `unknown` that satisfy `equation`.
    fn solve(
        &self,
        equation: Equation<Self::Expr>,
        unknown: &Symbol<ExprDom<Self::Expr>>,
    ) -> SolutionSet<Self::Expr>;
}

/// `lhs = rhs`, each side in the syntax of `E`. `=` has the lowest
/// precedence, so `x + a = b` is the equation between `x + a` and `b`. An
/// equation has exactly one `=`.
impl<E: Expression + FromAst> FromAst for Equation<E> {
    fn grammar() -> anyhow::Result<Grammar> {
        Self::with_equals_sign(E::grammar()?)
    }

    fn from_ast(ast: Ast) -> Result<Self, ParseError> {
        match ast {
            Ast::Infix(op, lhs, rhs)
                if op == "=" && !Self::has_equals_sign(&lhs) && !Self::has_equals_sign(&rhs) =>
            {
                Ok(Self::new(E::from_ast(*lhs)?, E::from_ast(*rhs)?))
            }
            ast if Self::has_equals_sign(&ast) => Err(ParseError::new(
                "`=` must be the outermost operator of an equation",
            )),
            _ => Err(ParseError::new(
                "an equation needs `=` between its two sides",
            )),
        }
    }
}

impl<E: Expression + FromAst> FromStr for Equation<E> {
    type Err = anyhow::Error;

    fn from_str(s: &str) -> Result<Self, Self::Err> {
        Self::parse(s)
    }
}

// ================================================================================
// Systems of equations
// ================================================================================

/// A finite system of equations over one set: the proposition that all of
/// them hold at once. Which symbols are the unknowns is chosen when the
/// system is solved; every other symbol is a parameter.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct System<E: Expression> {
    /// The equations, in the order they were written.
    pub equations: Vec<Equation<E>>,
}

impl<E: Expression> System<E> {
    /// The system of `equations`.
    pub fn new(equations: Vec<Equation<E>>) -> Self {
        Self { equations }
    }

    /// Replaces `sym` by `expr` in every equation.
    pub fn substitute(&mut self, sym: Symbol<ExprDom<E>>, expr: &E) {
        for equation in &mut self.equations {
            equation.substitute(sym.clone(), expr);
        }
    }

    /// The system with `sym` replaced by `expr` in every equation.
    pub fn substituted(mut self, sym: Symbol<ExprDom<E>>, expr: &E) -> Self {
        self.substitute(sym, expr);
        self
    }

    /// The symbols that occur in the system, each once, in their order.
    pub fn free_symbols(&self) -> BTreeSet<&Symbol<ExprDom<E>>> {
        self.equations
            .iter()
            .flat_map(|equation| [&equation.lhs, &equation.rhs])
            .flat_map(Expression::free_symbols)
            .collect()
    }

    /// `count` symbols that do not occur in the system and are not among
    /// `unknowns`, for a solver to name the parameters of a family with.
    pub fn fresh_parameters(
        &self,
        unknowns: &[Symbol<ExprDom<E>>],
        count: usize,
    ) -> Vec<Symbol<ExprDom<E>>> {
        let taken = self.free_symbols();
        (1..)
            .map(|index| Symbol::new(format!("t{index}")))
            .filter(|candidate| !taken.contains(candidate) && !unknowns.contains(candidate))
            .take(count)
            .collect()
    }

    /// The tuples of values of `unknowns` that satisfy every equation, as
    /// `solver` describes them.
    pub fn solve_for<S>(self, unknowns: &[Symbol<ExprDom<E>>], solver: &S) -> SystemSolutionSet<E>
    where
        S: SystemSolver<Expr = E>,
    {
        solver.solve(self, unknowns)
    }
}

/// The equations in the syntax [`FromStr`] reads, separated by `; `.
impl<E: Expression + ToAst> std::fmt::Display for System<E> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        for (index, equation) in self.equations.iter().enumerate() {
            if index > 0 {
                f.write_str("; ")?;
            }
            equation.fmt(f)?;
        }
        Ok(())
    }
}

/// Equations in the syntax of [`Equation`], separated by `;` or by line
/// breaks. Blank entries are skipped, so a trailing separator is allowed.
impl<E: Expression + FromAst> FromStr for System<E> {
    type Err = anyhow::Error;

    fn from_str(s: &str) -> Result<Self, Self::Err> {
        s.split([';', '\n'])
            .map(str::trim)
            .filter(|entry| !entry.is_empty())
            .map(str::parse)
            .collect::<Result<_, _>>()
            .map(Self::new)
    }
}

/// A set of tuples of the domain, one component per unknown, as a solver
/// of systems describes it. For a system with unknowns `x_1, ..., x_n`, a
/// solver returns the set of `(x_1, ..., x_n)` satisfying every equation
/// exactly, as a function of the other symbols. It may describe that set
/// coarsely, never wrongly.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum SystemSolutionSet<E: Expression> {
    /// No tuple satisfies the system.
    Empty,
    /// The tuples `values`, one expression per unknown in the order the
    /// unknowns were given, as each of `parameters` ranges over the whole
    /// domain independently. With no parameters it is a single tuple.
    Family {
        /// The value of each unknown, in terms of the parameters.
        values: Vec<E>,
        /// The symbols that range over the domain.
        parameters: Vec<Symbol<ExprDom<E>>>,
    },
    /// The union of the listed sets.
    Union(Vec<Self>),
    /// The solutions of the system it holds, when the solver can say no
    /// more about them.
    Condition(System<E>),
}

impl<E: Expression> SystemSolutionSet<E> {
    /// The single tuple `values`.
    pub fn point(values: Vec<E>) -> Self {
        Self::Family {
            values,
            parameters: Vec::new(),
        }
    }
}

/// The set in braces: `{}` when it is empty, `{(a, b)}` for a single
/// tuple, `{(a, b) : t1, t2}` for a family with the parameters `t1` and
/// `t2`, the parts of a union joined by `or`, and `{lhs = rhs; ...}` for
/// a condition.
impl<E: Expression + ToAst> std::fmt::Display for SystemSolutionSet<E> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Empty => f.write_str("{}"),
            Self::Family { values, parameters } => {
                f.write_str("{(")?;
                for (index, value) in values.iter().enumerate() {
                    if index > 0 {
                        f.write_str(", ")?;
                    }
                    value.write_source(f)?;
                }
                f.write_str(")")?;
                for (index, parameter) in parameters.iter().enumerate() {
                    f.write_str(if index > 0 { ", " } else { " : " })?;
                    parameter.fmt(f)?;
                }
                f.write_str("}")
            }
            Self::Union(parts) if parts.is_empty() => f.write_str("{}"),
            Self::Union(parts) => {
                for (index, part) in parts.iter().enumerate() {
                    if index > 0 {
                        f.write_str(" or ")?;
                    }
                    part.fmt(f)?;
                }
                Ok(())
            }
            Self::Condition(system) => write!(f, "{{{system}}}"),
        }
    }
}

/// A method of solving a system of equations for several unknowns at once,
/// the counterpart of [`Solver`] for systems.
pub trait SystemSolver {
    /// The kind of expression the systems it solves are written in.
    type Expr: Expression;

    /// The set of tuples of values of `unknowns` that satisfy `system`.
    fn solve(
        &self,
        system: System<Self::Expr>,
        unknowns: &[Symbol<ExprDom<Self::Expr>>],
    ) -> SystemSolutionSet<Self::Expr>;
}
