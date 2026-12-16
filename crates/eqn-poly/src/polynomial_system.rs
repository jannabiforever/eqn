//! Systems of polynomial equations over a field, solved through a
//! lexicographic Groebner basis of the ideal the equations generate.

use std::collections::BTreeMap;

use eqn_algebra::field::Field;
use eqn_algebra::ring::RingExpr;
use eqn_algebra::ring::domain::UniqueFactorizationDomain;
use eqn_core::rewriter::Expression;
use eqn_core::solver::{Equation, SolutionSet, Solver, System, SystemSolutionSet, SystemSolver};
use eqn_core::symbol::Symbol;

use crate::groebner::{Lex, PolynomialIdeal};
use crate::solver::PolynomialSolver;
use crate::{Polynomial, PolynomialRing};

/// A partial point: the values of the unknowns a branch of the solution
/// determines. The unknowns it leaves out are free.
type Assignment<F> = BTreeMap<Symbol<<F as eqn_algebra::ring::SemiRing>::Domain>, RingExpr<F>>;

/// Solves a system of polynomial equations over a field `F` whose
/// polynomial ring factors, for the points with coordinates in `F`.
///
/// The equations generate an ideal `I`. A reduced lexicographic Groebner
/// basis of `I` contains a generator of `I \cap F[v]` for the least
/// variable `v` whenever that intersection is nonzero, which it is when
/// the system has finitely many solutions over the algebraic closure. Each
/// root of that polynomial in `F` is substituted for `v`, and the smaller
/// system is solved the same way. An unknown that no equation constrains
/// on a branch becomes a parameter.
///
/// When a branch has infinitely many solutions that are not of that form,
/// or the coefficients depend on symbols that are not unknowns, the system
/// is returned as a condition.
#[derive_where::derive_where(Default)]
pub struct PolynomialSystemSolver<F: Field> {
    _marker: std::marker::PhantomData<F>,
}

impl<F> PolynomialSystemSolver<F>
where
    F: Field,
    PolynomialRing<F>: UniqueFactorizationDomain<Domain = Polynomial<F>>,
{
    /// The solver over `F`.
    pub fn new() -> Self {
        Self::default()
    }

    /// The partial points whose completions, by any values of the unknowns
    /// they leave out, are exactly the common zeros of `polynomials`; or
    /// `None` when the zeros are not a finite union of such sets that this
    /// method finds.
    fn assignments(polynomials: Vec<Polynomial<F>>) -> Option<Vec<Assignment<F>>> {
        let ideal = PolynomialIdeal::<F, Lex>::generated_by(polynomials);
        if !ideal.is_proper() {
            return Some(Vec::new());
        }
        if ideal.basis().is_empty() {
            return Some(vec![Assignment::<F>::new()]);
        }
        let (eliminant, unknown) = ideal.basis().iter().find_map(|g| {
            let symbols = g.symbols();
            let unknown = symbols.first()?.clone();
            (symbols.len() == 1).then_some((g, unknown))
        })?;
        let equation = Equation::new(eliminant.clone().into_expr(), RingExpr::Const(F::zero()));
        let SolutionSet::Finite(roots) = PolynomialSolver::<F>::new().solve(equation, &unknown)
        else {
            return None;
        };

        let mut assignments = Vec::new();
        for root in roots {
            let at_root = ideal
                .basis()
                .iter()
                .cloned()
                .map(|g| RingExpr::from(g).substituted(unknown.clone(), &root).into())
                .collect();
            for mut assignment in Self::assignments(at_root)? {
                assignment.insert(unknown.clone(), root.clone());
                assignments.push(assignment);
            }
        }
        Some(assignments)
    }
}

impl<F> SystemSolver for PolynomialSystemSolver<F>
where
    F: Field,
    PolynomialRing<F>: UniqueFactorizationDomain<Domain = Polynomial<F>>,
{
    type Expr = RingExpr<F>;

    fn solve(
        &self,
        system: System<Self::Expr>,
        unknowns: &[Symbol<F::Domain>],
    ) -> SystemSolutionSet<Self::Expr> {
        let polynomials: Vec<_> = system
            .equations
            .iter()
            .cloned()
            .map(Polynomial::of_equation)
            .collect();
        // NOTE: with other symbols in the coefficients the ideal lives
        // over a field of rational functions, where a basis is only valid
        // away from the zeros of the denominators it divided by.
        if polynomials
            .iter()
            .any(|p| p.symbols().iter().any(|s| !unknowns.contains(s)))
        {
            return SystemSolutionSet::Condition(system);
        }
        let Some(assignments) = Self::assignments(polynomials) else {
            return SystemSolutionSet::Condition(system);
        };

        let mut families: Vec<_> = assignments
            .into_iter()
            .map(|assignment| {
                let free = unknowns
                    .iter()
                    .filter(|unknown| !assignment.contains_key(unknown))
                    .count();
                let parameters = system.fresh_parameters(unknowns, free);
                let mut unused = parameters.iter();
                let values = unknowns
                    .iter()
                    .map(|unknown| match assignment.get(unknown) {
                        Some(value) => value.clone(),
                        None => {
                            Polynomial::from(unused.next().expect("one per free unknown").clone())
                                .into_expr()
                        }
                    })
                    .collect();
                SystemSolutionSet::Family { values, parameters }
            })
            .collect();
        match families.len() {
            0 => SystemSolutionSet::Empty,
            1 => families.remove(0),
            _ => SystemSolutionSet::Union(families),
        }
    }
}

#[cfg(test)]
mod tests {
    use eqn_algebra::field::PrimeField;
    use eqn_algebra::number::{QAdd, QMul};
    use eqn_algebra::ring::rewriter::CommutativeRingRewriter;
    use eqn_algebra::ring::{CommutativeRing, RingElem};
    use eqn_parser::FromLiteral;

    use super::*;

    type Rationals = (QAdd, QMul);
    type F5 = PrimeField<5>;
    type Point<R> = Vec<RingExpr<R>>;

    fn system<R>(src: &str) -> System<RingExpr<R>>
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

    fn symbols<R: CommutativeRing, const N: usize>(names: [&str; N]) -> [Symbol<R::Domain>; N] {
        names.map(Symbol::new)
    }

    /// Whether `point` satisfies every equation.
    fn satisfies<R: CommutativeRing>(
        system: &System<RingExpr<R>>,
        unknowns: &[Symbol<R::Domain>],
        point: &[RingExpr<R>],
    ) -> bool {
        unknowns
            .iter()
            .zip(point)
            .fold(system.clone(), |system, (unknown, value)| {
                system.substituted(unknown.clone(), value)
            })
            .equations
            .into_iter()
            .all(|equation| Polynomial::of_equation(equation) == Polynomial::zero())
    }

    /// Every tuple of `length` elements of `F_5`.
    fn tuples(length: usize) -> Vec<Point<F5>> {
        (0..length).fold(vec![Vec::new()], |tuples, _| {
            tuples
                .into_iter()
                .flat_map(|tuple| {
                    (0..5).map(move |value| {
                        let mut longer = tuple.clone();
                        longer.push(RingExpr::Const(RingElem::<F5>::new(value)));
                        longer
                    })
                })
                .collect()
        })
    }

    /// The points of `F_5^n` in a solution set.
    fn points(set: SystemSolutionSet<RingExpr<F5>>) -> Vec<Point<F5>> {
        match set {
            SystemSolutionSet::Empty => Vec::new(),
            SystemSolutionSet::Family { values, parameters } => tuples(parameters.len())
                .into_iter()
                .map(|choice| {
                    values
                        .iter()
                        .map(|value| {
                            parameters
                                .iter()
                                .zip(&choice)
                                .fold(value.clone(), |value, (parameter, element)| {
                                    value.substituted(parameter.clone(), element)
                                })
                                .rewrite(&CommutativeRingRewriter::new())
                        })
                        .collect()
                })
                .collect(),
            SystemSolutionSet::Union(sets) => sets.into_iter().flat_map(points).collect(),
            SystemSolutionSet::Condition(system) => panic!("`{system}` was not solved"),
        }
    }

    /// Checks, over `F_5`, that the points the solver describes are exactly
    /// the points that satisfy the system, each described once.
    fn assert_solves_exactly<const N: usize>(src: &str, names: [&str; N]) {
        let system = system::<F5>(src);
        let unknowns = symbols::<F5, N>(names);
        let mut expected: Vec<_> = tuples(N)
            .into_iter()
            .filter(|point| satisfies(&system, &unknowns, point))
            .collect();
        let mut solved = points(system.solve_for(&unknowns, &PolynomialSystemSolver::<F5>::new()));

        let key = |point: &Point<F5>| format!("{point:?}");
        expected.sort_by_key(key);
        solved.sort_by_key(key);
        assert_eq!(solved, expected, "{src}");
    }

    #[test]
    fn every_solution_over_f5_is_found_and_nothing_else() {
        assert_solves_exactly("x^2 + y^2 = 1; x = y", ["x", "y"]);
        assert_solves_exactly("x^2 + y^2 = 1; x*y = 2", ["x", "y"]);
        assert_solves_exactly("x*y = 1; y*z = 2; x + z = 3", ["x", "y", "z"]);
        assert_solves_exactly("x^2 = 2", ["x"]);
        assert_solves_exactly("x^2 = x; x*y = y; y^2 = y", ["x", "y"]);
        assert_solves_exactly("x + y = 1; 2*x + 2*y = 3", ["x", "y"]);
    }

    #[test]
    fn an_unknown_that_a_branch_leaves_free_is_a_parameter() {
        assert_solves_exactly("x^2 = 1; (x - 1)*y = 0", ["x", "y"]);
        assert_solves_exactly("y^2 = 4", ["x", "y"]);
        assert_solves_exactly("0 = 0", ["x", "y"]);
    }

    #[test]
    fn a_circle_meets_a_line_in_the_rational_points_of_both() {
        let solved = system::<Rationals>("x^2 + y^2 = 25; x - y = 1").solve_for(
            &symbols::<Rationals, 2>(["x", "y"]),
            &PolynomialSystemSolver::new(),
        );

        let point = |x, y| SystemSolutionSet::point(vec![expr(x), expr(y)]);
        let SystemSolutionSet::Union(found) = solved else {
            panic!("two points were expected");
        };
        assert_eq!(found.len(), 2);
        assert!(found.contains(&point("4", "3")));
        assert!(found.contains(&point("0 - 3", "0 - 4")));
    }

    #[test]
    fn irrational_intersections_are_no_rational_solutions() {
        let solved = system::<Rationals>("x^2 + y^2 = 1; x = y").solve_for(
            &symbols::<Rationals, 2>(["x", "y"]),
            &PolynomialSystemSolver::new(),
        );

        assert_eq!(solved, SystemSolutionSet::Empty);
    }

    #[test]
    fn a_curve_is_left_as_a_condition() {
        let curve = system::<Rationals>("x^2 + y^2 = 1");
        let solved = curve.clone().solve_for(
            &symbols::<Rationals, 2>(["x", "y"]),
            &PolynomialSystemSolver::new(),
        );

        assert_eq!(solved, SystemSolutionSet::Condition(curve));
    }

    #[test]
    fn coefficients_in_other_symbols_leave_a_condition() {
        let with_parameter = system::<Rationals>("x^2 = a; x*y = 1");
        let solved = with_parameter.clone().solve_for(
            &symbols::<Rationals, 2>(["x", "y"]),
            &PolynomialSystemSolver::new(),
        );

        assert_eq!(solved, SystemSolutionSet::Condition(with_parameter));
    }

    #[test]
    fn the_unknowns_are_reported_in_the_order_they_were_given() {
        let source = system::<Rationals>("x = 1; y = 2");
        let solver = PolynomialSystemSolver::new();

        assert_eq!(
            source
                .clone()
                .solve_for(&symbols::<Rationals, 2>(["y", "x"]), &solver),
            SystemSolutionSet::point(vec![expr("2"), expr("1")])
        );
    }
}
