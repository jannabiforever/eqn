//! Equations between ring expressions over a commutative ring, solved by
//! reading `lhs - rhs` as a polynomial in the unknown whose coefficients are
//! polynomials in the other symbols.
//!
//! # Mental model
//!
//! Solving `f = g` for `x` is asking where the polynomial `f - g`, read in
//! `x`, vanishes. A root of a polynomial is a linear factor of it, so
//! solving is factoring: factor `f - g`, and each factor `a x + b` with `a`
//! a constant dividing `b` contributes the root `-b / a`. A factor of degree
//! two or more in `x` alone is irreducible and has no root in the ring.
//!
//! # Why this shape
//!
//! A solver answers in the ring the equation is written in. `2 x = 1` has
//! no solution over the integers, and that is the answer, `Finite([])`, not
//! a failure or a rational number the integers cannot hold. Which roots
//! exist is a fact about the ring, so the solver is parametrized by it.
//!
//! When what the roots are depends on the other symbols (`a x = 1` has a
//! root only where `a` is a unit), no list of roots is right for all of
//! them, and the solver returns the equation as a [`SolutionSet::Condition`]
//! instead of guessing. A solver may describe a solution set coarsely, but
//! never wrongly.
//!
//! [`PolynomialSolver`] needs the polynomial ring to be a unique
//! factorization domain, so it exists where [`crate::factor`] does, and
//! [`LinearSolver`] needs only division, so it works where factoring does
//! not.
//!
//! # Examples
//!
//! Over the integers the roots are the integer roots, and an irreducible
//! factor like `x^2 + 1` contributes none:
//!
//! ```
//! use eqn_algebra::number::{ZAdd, ZMul};
//! use eqn_algebra::ring::RingExpr;
//! use eqn_core::solver::{Equation, SolutionSet};
//! use eqn_core::symbol::Symbol;
//! use eqn_poly::solver::PolynomialSolver;
//!
//! type Equ = Equation<RingExpr<(ZAdd, ZMul)>>;
//! let x = Symbol::new("x");
//!
//! let equation = "(x - 1) (x + 2) (x^2 + 1) = 0".parse::<Equ>().unwrap();
//! let SolutionSet::Finite(roots) = equation.solve_for(&x, &PolynomialSolver::new()) else {
//!     panic!("the roots are finite");
//! };
//!
//! assert_eq!(roots.len(), 2);
//! assert!(roots.contains(&"1".parse().unwrap()));
//! ```
//!
//! An equation that is true for every `x` has every `x` as a solution, and
//! one with a symbolic coefficient is left as the condition it is:
//!
//! ```
//! use eqn_algebra::number::{ZAdd, ZMul};
//! use eqn_algebra::ring::RingExpr;
//! use eqn_core::solver::{Equation, SolutionSet};
//! use eqn_core::symbol::Symbol;
//! use eqn_poly::solver::LinearSolver;
//!
//! type Equ = Equation<RingExpr<(ZAdd, ZMul)>>;
//! let x = Symbol::new("x");
//! let solver = LinearSolver::new();
//!
//! let identity = "x + 1 = 1 + x".parse::<Equ>().unwrap();
//! assert_eq!(identity.solve_for(&x, &solver), SolutionSet::All);
//!
//! let depends = "a x = 1".parse::<Equ>().unwrap();
//! assert!(matches!(
//!     depends.solve_for(&x, &solver),
//!     SolutionSet::Condition(_)
//! ));
//! ```
//!
//! # See also
//!
//! - [`crate::factor`]: the factoring `PolynomialSolver` is built on.
//! - [`crate::linear_system`], [`crate::polynomial_system`]: several equations
//!   in several unknowns.
//! - [`crate::real_algebraic`], [`crate::algebraic`]: the roots that lie
//!   outside the coefficient ring.
//! - `eqn_core::solver`: `Solver`, `SolutionSet` and the other solvers.

use eqn_algebra::ring::domain::{EuclideanDomain, UniqueFactorizationDomain};
use eqn_algebra::ring::rewriter::CommutativeRingRewriter;
use eqn_algebra::ring::{CommutativeRing, RingElem, RingExpr};
use eqn_core::rewriter::Expression;
use eqn_core::solver::{Equation, SolutionSet, Solver};
use eqn_core::symbol::Symbol;

use crate::{Polynomial, PolynomialRing};

impl<R: CommutativeRing> Polynomial<R> {
    /// `lhs - rhs`, which vanishes exactly where the equation holds.
    pub(crate) fn of_equation(equation: Equation<RingExpr<R>>) -> Self {
        Self::from(equation.lhs) + -Self::from(equation.rhs)
    }

    /// The coefficient, when the polynomial is a constant.
    pub(crate) fn as_constant(&self) -> Option<&RingElem<R>> {
        self.terms.is_empty().then_some(&self.constant)
    }

    /// The polynomial as an expression in the normal form of the
    /// commutative ring laws.
    pub(crate) fn into_expr(self) -> RingExpr<R> {
        RingExpr::from(self).rewrite(&CommutativeRingRewriter::new())
    }

    /// The equation `self = 0`, as the condition a solver returns.
    pub(crate) fn into_condition(self) -> SolutionSet<RingExpr<R>> {
        SolutionSet::Condition(Equation::new(self.into_expr(), RingExpr::Const(R::zero())))
    }
}

impl<R: EuclideanDomain> Polynomial<R> {
    /// The `q` with `divisor q = self`, when `divisor` divides every
    /// coefficient.
    pub(crate) fn checked_scalar_div(self, divisor: &RingElem<R>) -> Option<Self> {
        self.into_terms()
            .map(|(monomial, c)| {
                let (quotient, remainder) = R::div_rem(c, divisor);
                (remainder == R::zero()).then_some((monomial, quotient))
            })
            .collect::<Option<Vec<_>>>()
            .map(Self::from_iter)
    }

    /// The root in `R` of `a x + b`, as a function of the other symbols:
    /// `Ok(Some(-b / a))` when the constant `a` divides `b` coefficientwise,
    /// `Ok(None)` when there is none for any value of the other symbols,
    /// and `Err` when whether there is one depends on their values.
    fn linear_root(a: &Self, b: Self) -> Result<Option<Self>, ()> {
        let a = a.as_constant().ok_or(())?;
        let constant = b.as_constant().is_some();
        match (-b).checked_scalar_div(a) {
            Some(root) => Ok(Some(root)),
            None if constant => Ok(None),
            None => Err(()),
        }
    }
}

/// Solves equations of degree at most one in the unknown over a Euclidean
/// domain. `a x + b = 0` with `a` a nonzero constant has the one solution
/// `-b / a` when `a` divides `b`; with no other symbol it has none when `a`
/// does not. Any other equation is returned as a condition.
#[derive_where::derive_where(Default)]
pub struct LinearSolver<R: EuclideanDomain> {
    _marker: std::marker::PhantomData<R>,
}

impl<R: EuclideanDomain> LinearSolver<R> {
    /// The solver over `R`.
    pub fn new() -> Self {
        Self::default()
    }
}

impl<R: EuclideanDomain> Solver for LinearSolver<R> {
    type Expr = RingExpr<R>;

    fn solve(
        &self,
        equation: Equation<Self::Expr>,
        unknown: &Symbol<R::Domain>,
    ) -> SolutionSet<Self::Expr> {
        let p = Polynomial::of_equation(equation);
        match p.clone().in_symbol(unknown).into_coefficients().as_slice() {
            [] => SolutionSet::All,
            [b] if b.as_constant().is_some() => SolutionSet::Finite(vec![]),
            [b, a] => match Polynomial::linear_root(a, b.clone()) {
                Ok(root) => {
                    SolutionSet::Finite(root.into_iter().map(Polynomial::into_expr).collect())
                }
                Err(()) => p.into_condition(),
            },
            _ => p.into_condition(),
        }
    }
}

/// Solves polynomial equations in the unknown over a Euclidean domain whose
/// polynomial ring factors. `lhs - rhs` is factored, and the solutions are
/// the roots of its irreducible factors: `a x + b` with `a` a constant that
/// divides `b` has the root `-b / a`, and a factor in the unknown alone with
/// no root in `R` contributes none, since an irreducible of degree two or
/// more has no root. When the roots of a factor depend on the other
/// symbols, the equation is returned as a condition.
#[derive_where::derive_where(Default)]
pub struct PolynomialSolver<R: EuclideanDomain> {
    _marker: std::marker::PhantomData<R>,
}

impl<R: EuclideanDomain> PolynomialSolver<R> {
    /// The solver over `R`.
    pub fn new() -> Self {
        Self::default()
    }
}

// NOTE: the bound restates the domain of `PolynomialRing<R>`, which a
// where clause otherwise hides from the compiler.
impl<R> Solver for PolynomialSolver<R>
where
    R: EuclideanDomain,
    PolynomialRing<R>: UniqueFactorizationDomain<Domain = Polynomial<R>>,
{
    type Expr = RingExpr<R>;

    fn solve(
        &self,
        equation: Equation<Self::Expr>,
        unknown: &Symbol<R::Domain>,
    ) -> SolutionSet<Self::Expr> {
        let p = Polynomial::of_equation(equation);
        if p == Polynomial::zero() {
            return SolutionSet::All;
        }

        let mut roots = Vec::new();
        for (factor, _) in PolynomialRing::<R>::factor(p.clone()).factors {
            let in_unknown = factor.clone().in_symbol(unknown).into_coefficients();
            match in_unknown.as_slice() {
                [b] if b.as_constant().is_some() => {}
                [b, a] => match Polynomial::linear_root(a, b.clone()) {
                    Ok(root) => roots.extend(root),
                    Err(()) => return p.into_condition(),
                },
                [_, _, _, ..] if factor.symbols().len() == 1 => {}
                _ => return p.into_condition(),
            }
        }
        SolutionSet::Finite(roots.into_iter().map(Polynomial::into_expr).collect())
    }
}

#[cfg(test)]
mod tests {
    use eqn_algebra::field::{Field, PrimeField};
    use eqn_algebra::module::Module;
    use eqn_algebra::number::{QAdd, QMul, ZAdd, ZMul};
    use eqn_algebra::ring::SemiRing;
    use eqn_core::set::Set;
    use eqn_parser::FromLiteral;

    use super::*;

    type Integers = (ZAdd, ZMul);
    type Rationals = (QAdd, QMul);
    type F5 = PrimeField<5>;
    type F7 = PrimeField<7>;

    fn equation<R>(src: &str) -> Equation<RingExpr<R>>
    where
        R: CommutativeRing,
        RingElem<R>: FromLiteral,
    {
        src.parse().unwrap()
    }

    fn expr<R>(src: &str) -> RingExpr<R>
    where
        R: CommutativeRing,
        RingElem<R>: FromLiteral,
    {
        src.parse::<RingExpr<R>>()
            .unwrap()
            .rewrite(&CommutativeRingRewriter::new())
    }

    /// The equation with both sides in normal form.
    fn normal<R>(src: &str) -> Equation<RingExpr<R>>
    where
        R: CommutativeRing,
        RingElem<R>: FromLiteral,
    {
        let Equation { lhs, rhs } = equation(src);
        let rewriter = CommutativeRingRewriter::new();
        Equation::new(lhs.rewrite(&rewriter), rhs.rewrite(&rewriter))
    }

    fn x<D: Set>() -> Symbol<D> {
        Symbol::new("x")
    }

    /// Whether both sides evaluate to the same polynomial. The rewriter
    /// does not expand powers of sums, so `(-y)^2` and `y^2` differ there.
    fn holds<R: CommutativeRing>(equation: Equation<RingExpr<R>>) -> bool {
        Polynomial::of_equation(equation) == Polynomial::zero()
    }

    /// The elements `g` of `elements` with `lhs[x := g] = rhs[x := g]`.
    fn satisfying<R: CommutativeRing>(
        equation: &Equation<RingExpr<R>>,
        elements: &[RingElem<R>],
    ) -> Vec<RingElem<R>> {
        elements
            .iter()
            .filter(|g| {
                holds(
                    equation
                        .clone()
                        .substituted(x(), &RingExpr::Const((*g).clone())),
                )
            })
            .cloned()
            .collect()
    }

    /// Checks the solution set of `equation` against every element of a
    /// finite ring.
    fn assert_solves_exactly<R, S>(
        solver: &S,
        equation: Equation<RingExpr<R>>,
        elements: &[RingElem<R>],
    ) where
        R: CommutativeRing,
        S: Solver<Expr = RingExpr<R>>,
    {
        let solved = match equation.clone().solve_for(&x(), solver) {
            SolutionSet::Finite(values) => {
                let found: Vec<_> = elements
                    .iter()
                    .filter(|g| values.contains(&RingExpr::Const((*g).clone())))
                    .cloned()
                    .collect();
                assert_eq!(found.len(), values.len(), "{values:?} for {equation:?}");
                found
            }
            SolutionSet::All => elements.to_vec(),
            SolutionSet::Condition(condition) => satisfying(&condition, elements),
        };
        assert_eq!(solved, satisfying(&equation, elements), "{equation:?}");
    }

    /// Checks that each solution of `src` satisfies it.
    fn assert_satisfies<R, S>(solver: &S, src: &str)
    where
        R: CommutativeRing,
        RingElem<R>: FromLiteral,
        S: Solver<Expr = RingExpr<R>>,
    {
        let SolutionSet::Finite(solutions) = equation::<R>(src).solve_for(&x(), solver) else {
            panic!("`{src}` was not solved");
        };
        assert!(!solutions.is_empty(), "`{src}` has a solution");
        for solution in solutions {
            assert!(
                holds(equation::<R>(src).substituted(x(), &solution)),
                "{src}"
            );
        }
    }

    #[test]
    fn every_solution_of_a_linear_equation_over_f5_is_found_and_nothing_else() {
        let elements: Vec<_> = (0..5).map(RingElem::<F5>::new).collect();
        for src in [
            "2 x + 1 = 0",
            "3 x = 4 x + 2",
            "x + 1 = x",
            "x = x",
            "2 = 7",
            "x^2 = 4",
            "(x - 1) x = x^2 + 3",
        ] {
            assert_solves_exactly(&LinearSolver::<F5>::new(), equation(src), &elements);
        }
    }

    #[test]
    fn the_solution_with_parameters_satisfies_the_equation() {
        for src in ["2 x + a = b", "a + x = 3 (b - x)", "x - a b = 1 - x"] {
            assert_satisfies(&LinearSolver::<Rationals>::new(), src);
        }
        for src in ["2 x = 4 a + 6", "a - 3 x = 4 a + 9 b"] {
            assert_satisfies(&LinearSolver::<Integers>::new(), src);
        }
    }

    #[test]
    fn the_unknown_is_divided_out_over_the_rationals() {
        let half = Rationals::invert(Rationals::from_usize(2));
        let quotient = PolynomialRing::<Rationals>::scale(half, "b - a".parse().unwrap());

        assert_eq!(
            equation("2 x + a = b").solve_for(&x(), &LinearSolver::<Rationals>::new()),
            SolutionSet::Finite(vec![quotient.into_expr()])
        );
    }

    #[test]
    fn over_the_integers_a_coefficient_that_does_not_divide_leaves_no_solution() {
        let solver = LinearSolver::<Integers>::new();

        assert_eq!(
            equation("2 x = 4").solve_for(&x(), &solver),
            SolutionSet::Finite(vec![expr("2")])
        );
        assert_eq!(
            equation("2 x = 2 a + 4").solve_for(&x(), &solver),
            SolutionSet::Finite(vec![expr("a + 2")])
        );
        assert_eq!(
            equation("2 x = 3").solve_for(&x(), &solver),
            SolutionSet::Finite(vec![])
        );
    }

    #[test]
    fn divisibility_that_depends_on_a_parameter_leaves_a_condition() {
        assert_eq!(
            equation("2 x = a").solve_for(&x(), &LinearSolver::<Integers>::new()),
            SolutionSet::Condition(normal("2 x - a = 0"))
        );
    }

    #[test]
    fn a_coefficient_that_depends_on_a_parameter_leaves_a_condition() {
        assert_eq!(
            equation("a x = b").solve_for(&x(), &LinearSolver::<Rationals>::new()),
            SolutionSet::Condition(normal("a x - b = 0"))
        );
    }

    #[test]
    fn an_equation_free_of_the_unknown_holds_everywhere_nowhere_or_on_a_condition() {
        let solver = LinearSolver::<Rationals>::new();

        assert_eq!(
            equation("x + a = a + x").solve_for(&x(), &solver),
            SolutionSet::All
        );
        assert_eq!(
            equation("x + 1 = x").solve_for(&x(), &solver),
            SolutionSet::Finite(vec![])
        );
        assert_eq!(
            equation("x + a = x + b").solve_for(&x(), &solver),
            SolutionSet::Condition(normal("a - b = 0"))
        );
    }

    #[test]
    fn solutions_and_conditions_are_in_normal_form() {
        fn expressions(set: SolutionSet<RingExpr<Rationals>>) -> Vec<RingExpr<Rationals>> {
            match set {
                SolutionSet::Finite(values) => values,
                SolutionSet::All => vec![],
                SolutionSet::Condition(Equation { lhs, rhs }) => vec![lhs, rhs],
            }
        }

        for src in ["2 x + a = b", "a x = b", "x^2 = a", "x + a = x + b"] {
            let solved = equation(src).solve_for(&x(), &LinearSolver::<Rationals>::new());
            for e in expressions(solved) {
                assert_eq!(e.rewritten(&CommutativeRingRewriter::new()), e, "{src}");
            }
        }
    }

    /// Checks that `set` lists exactly the values of `expected`.
    fn assert_finite<R>(set: SolutionSet<RingExpr<R>>, expected: &[&str])
    where
        R: CommutativeRing,
        RingElem<R>: FromLiteral,
    {
        let SolutionSet::Finite(values) = set else {
            panic!("{set:?} is not finite");
        };
        assert_eq!(values.len(), expected.len(), "{values:?}");
        for src in expected {
            assert!(values.contains(&expr(src)), "{src} in {values:?}");
        }
    }

    #[test]
    fn every_root_of_a_polynomial_over_a_prime_field_is_found_and_nothing_else() {
        let sources = [
            "x^2 + 1 = 0",
            "x^5 = x",
            "x^3 = 1",
            "x^4 + 4 = 0",
            "(x - 1)^2 (x + 2) = 0",
            "x^3 + x + 1 = 0",
            "x^2 = x^2 + 1",
            "2 x + 1 = 0",
            "x = x",
        ];
        let f5: Vec<_> = (0..5).map(RingElem::<F5>::new).collect();
        let f7: Vec<_> = (0..7).map(RingElem::<F7>::new).collect();
        for src in sources {
            assert_solves_exactly(&PolynomialSolver::<F5>::new(), equation(src), &f5);
            assert_solves_exactly(&PolynomialSolver::<F7>::new(), equation(src), &f7);
        }
    }

    #[test]
    fn every_root_with_parameters_satisfies_the_equation() {
        for src in [
            "x^3 = x",
            "x^2 = y^2",
            "(x - y) (2 x + 3 y) = 0",
            "x^2 - (y + 1) x + y = 0",
            "x^3 + 1 = 0",
        ] {
            assert_satisfies(&PolynomialSolver::<Rationals>::new(), src);
        }
        for src in ["2 x^2 = 8", "(x - a)^2 (x + 2 a) = 0"] {
            assert_satisfies(&PolynomialSolver::<Integers>::new(), src);
        }
    }

    #[test]
    fn the_roots_are_the_linear_factors_over_the_rationals() {
        let solver = PolynomialSolver::<Rationals>::new();

        assert_finite(
            equation("x^3 = x").solve_for(&x(), &solver),
            &["0", "1", "-1"],
        );
        assert_finite(equation("x^2 = y^2").solve_for(&x(), &solver), &["y", "-y"]);
        assert_finite(equation("x^4 = 4").solve_for(&x(), &solver), &[]);
    }

    #[test]
    fn over_the_integers_a_rational_root_is_no_root() {
        let solver = PolynomialSolver::<Integers>::new();

        assert_finite(equation("4 x^2 = 1").solve_for(&x(), &solver), &[]);
        assert_finite(
            equation("(x - 1)^2 (2 x + 1) = 0").solve_for(&x(), &solver),
            &["1"],
        );
        assert_finite(equation("2 x^2 = 8").solve_for(&x(), &solver), &["2", "-2"]);
    }

    #[test]
    fn roots_that_depend_on_a_parameter_leave_a_condition() {
        let solver = PolynomialSolver::<Rationals>::new();

        assert_eq!(
            equation("x^2 = y").solve_for(&x(), &solver),
            SolutionSet::Condition(normal("x^2 - y = 0"))
        );
        assert_eq!(
            equation("(x - 1) y = 0").solve_for(&x(), &solver),
            SolutionSet::Condition(normal("x y - y = 0"))
        );
        assert_eq!(
            equation("2 x = y").solve_for(&x(), &PolynomialSolver::<Integers>::new()),
            SolutionSet::Condition(normal("2 x - y = 0"))
        );
    }

    #[test]
    fn polynomial_solutions_and_conditions_are_in_normal_form() {
        fn expressions(set: SolutionSet<RingExpr<Rationals>>) -> Vec<RingExpr<Rationals>> {
            match set {
                SolutionSet::Finite(values) => values,
                SolutionSet::All => vec![],
                SolutionSet::Condition(Equation { lhs, rhs }) => vec![lhs, rhs],
            }
        }

        for src in ["x^2 = y^2", "(2 x - y) (x + 3) = 0", "x^2 = y", "y x = y"] {
            let solved = equation(src).solve_for(&x(), &PolynomialSolver::<Rationals>::new());
            for e in expressions(solved) {
                assert_eq!(e.rewritten(&CommutativeRingRewriter::new()), e, "{src}");
            }
        }
    }
}
