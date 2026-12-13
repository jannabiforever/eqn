//! Equations between ring expressions over a commutative ring, solved by
//! reading `lhs - rhs` as a polynomial in the unknown whose coefficients are
//! polynomials in the other symbols.

use eqn_algebra::ring::domain::EuclideanDomain;
use eqn_algebra::ring::rewriter::CommutativeRingRewriter;
use eqn_algebra::ring::{CommutativeRing, RingElem, RingExpr};
use eqn_core::rewriter::Expression;
use eqn_core::solver::{Equation, SolutionSet, Solver};
use eqn_core::symbol::Symbol;

use crate::Polynomial;

impl<R: CommutativeRing> Polynomial<R> {
    /// `lhs - rhs`, which vanishes exactly where the equation holds.
    fn of_equation(equation: Equation<RingExpr<R>>) -> Self {
        Self::from(equation.lhs) + -Self::from(equation.rhs)
    }

    /// The coefficient, when the polynomial is a constant.
    fn as_constant(&self) -> Option<&RingElem<R>> {
        self.terms.is_empty().then_some(&self.constant)
    }

    /// The polynomial as an expression in the normal form of the
    /// commutative ring laws.
    fn into_expr(self) -> RingExpr<R> {
        RingExpr::from(self).rewrite(&CommutativeRingRewriter::new())
    }

    /// The equation `self = 0`, as the condition a solver returns.
    fn into_condition(self) -> SolutionSet<RingExpr<R>> {
        SolutionSet::Condition(Equation::new(self.into_expr(), RingExpr::Const(R::zero())))
    }
}

impl<R: EuclideanDomain> Polynomial<R> {
    /// The `q` with `divisor q = self`, when `divisor` divides every
    /// coefficient.
    fn checked_scalar_div(self, divisor: &RingElem<R>) -> Option<Self> {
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

#[cfg(test)]
mod tests {
    use eqn_algebra::field::{Field, PrimeField};
    use eqn_algebra::module::Module;
    use eqn_algebra::operator_impl::{QAdd, QMul, ZAdd, ZMul};
    use eqn_algebra::ring::SemiRing;
    use eqn_core::set::Set;
    use eqn_parser::FromLiteral;

    use super::*;
    use crate::PolynomialRing;

    type Integers = (ZAdd, ZMul);
    type Rationals = (QAdd, QMul);
    type F5 = PrimeField<5>;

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

    fn holds<R: CommutativeRing>(equation: Equation<RingExpr<R>>) -> bool {
        let rewriter = CommutativeRingRewriter::new();
        equation.lhs.rewrite(&rewriter) == equation.rhs.rewrite(&rewriter)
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
}
