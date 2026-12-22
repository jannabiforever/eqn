//! Systems of polynomial equations over a field, solved through a
//! lexicographic Groebner basis of the ideal the equations generate.
//!
//! # Mental model
//!
//! Solving a system is eliminating unknowns one at a time, as in
//! Gaussian elimination, except that the equations are not linear. The
//! lexicographic Groebner basis of the ideal the equations generate is the
//! triangular form: one element involves only the last unknown, the next
//! the last two, and so on. Solve the one-unknown polynomial, substitute
//! each root back, and what is left is a smaller system of the same
//! kind.
//!
//! # Why this shape
//!
//! The solver reads the system as an ideal, so what it answers depends only
//! on the ideal and not on how the equations were written down. It works
//! over a field whose polynomial ring factors, because the roots of the
//! eliminant are the factors of degree one, and it is the same
//! [`PolynomialSolver`] that finds them.
//!
//! Points of the system in the coefficient field are what is returned, so
//! a system whose solutions are irrational has none *over that field*.
//! Where the solutions are not isolated (a curve), it says so, with the
//! basis of the ideal as the condition, which is a correct and complete
//! description and not a failed attempt.
//!
//! # Examples
//!
//! A circle meets a line in two rational points:
//!
//! ```
//! use eqn_algebra::number::{QAdd, QMul};
//! use eqn_algebra::ring::RingExpr;
//! use eqn_core::solver::{System, SystemSolutionSet};
//! use eqn_core::symbol::Symbol;
//! use eqn_poly::polynomial_system::PolynomialSystemSolver;
//!
//! type Sys = System<RingExpr<(QAdd, QMul)>>;
//! let unknowns = [Symbol::new("x"), Symbol::new("y")];
//!
//! let system = "x^2 + y^2 = 25; x - y = 1".parse::<Sys>().unwrap();
//! let solved = system.solve_for(&unknowns, &PolynomialSystemSolver::new());
//!
//! let SystemSolutionSet::Union(points) = solved else {
//!     panic!("two points were expected");
//! };
//! assert_eq!(points.len(), 2);
//! assert!(points.contains(&SystemSolutionSet::point(vec![
//!     "4".parse().unwrap(),
//!     "3".parse().unwrap()
//! ])));
//! ```
//!
//! The diagonal meets the unit circle at irrational points, so over the
//! rationals the system has no solution, while the circle alone is a curve
//! and is returned as the condition it is:
//!
//! ```
//! use eqn_algebra::number::{QAdd, QMul};
//! use eqn_algebra::ring::RingExpr;
//! use eqn_core::solver::{System, SystemSolutionSet};
//! use eqn_core::symbol::Symbol;
//! use eqn_poly::polynomial_system::PolynomialSystemSolver;
//!
//! type Sys = System<RingExpr<(QAdd, QMul)>>;
//! let unknowns = [Symbol::new("x"), Symbol::new("y")];
//! let solver = PolynomialSystemSolver::new();
//!
//! let diagonal = "x^2 + y^2 = 1; x = y".parse::<Sys>().unwrap();
//! assert_eq!(
//!     diagonal.solve_for(&unknowns, &solver),
//!     SystemSolutionSet::Empty
//! );
//!
//! let circle = "x^2 + y^2 = 1".parse::<Sys>().unwrap();
//! assert!(matches!(
//!     circle.solve_for(&unknowns, &solver),
//!     SystemSolutionSet::Condition(_)
//! ));
//! ```
//!
//! # See also
//!
//! - [`crate::groebner`]: the ideals and bases the solver computes with.
//! - [`crate::solver`]: the one-unknown solver run on each eliminant.
//! - [`crate::linear_system`]: the linear case, solved without a basis.
//! - [`crate::real_algebraic`], [`crate::algebraic`]: the coordinates of the
//!   irrational points.

use std::collections::BTreeMap;

use eqn_algebra::field::Field;
use eqn_algebra::ring::RingExpr;
use eqn_algebra::ring::domain::UniqueFactorizationDomain;
use eqn_core::rewriter::Expression;
use eqn_core::solver::{Equation, SolutionSet, Solver, System, SystemSolutionSet, SystemSolver};
use eqn_core::symbol::Symbol;

use crate::groebner::{DegRevLex, Lex, PolynomialIdeal};
use crate::solver::PolynomialSolver;
use crate::{Polynomial, PolynomialRing};

/// A part of the common zeros of a system: the points at which each
/// unknown in `values` takes its value and every polynomial of `rest`
/// vanishes. The unknowns that occur in neither are free.
struct Branch<F: Field> {
    values: BTreeMap<Symbol<F::Domain>, RingExpr<F>>,
    rest: Vec<Polynomial<F>>,
}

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
/// A branch with infinitely many solutions that are not of that form is
/// returned as a condition: the reduced lexicographic Groebner basis of
/// the branch, whose elements in the least `k` variables generate, for
/// each `k`, every consequence of the branch in those variables alone.
/// When the coefficients depend on symbols that are not unknowns, the
/// system itself is returned as a condition.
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

    /// The ideal `polynomials` generate, in the lexicographic order.
    fn ideal(polynomials: Vec<Polynomial<F>>) -> PolynomialIdeal<F, Lex> {
        // NOTE: a basis in the degree order is the cheaper one to complete,
        // and changing its order costs linear algebra alone when the zeros
        // are finitely many.
        PolynomialIdeal::<F, DegRevLex>::generated_by(polynomials).in_order()
    }

    /// Branches whose union is the set of common zeros of `polynomials`
    /// with coordinates in `F`, no point lying on two of them.
    fn branches(polynomials: Vec<Polynomial<F>>) -> Vec<Branch<F>> {
        let ideal = Self::ideal(polynomials);
        if !ideal.is_proper() {
            return Vec::new();
        }
        let unsolved = || Branch {
            values: BTreeMap::new(),
            rest: ideal.basis().to_vec(),
        };
        let eliminant = ideal.basis().iter().find_map(|g| {
            let symbols = g.symbols();
            let unknown = symbols.first()?.clone();
            (symbols.len() == 1).then_some((g, unknown))
        });
        let Some((eliminant, unknown)) = eliminant else {
            return vec![unsolved()];
        };
        let equation = Equation::new(eliminant.clone().into_expr(), RingExpr::Const(F::zero()));
        let SolutionSet::Finite(roots) = PolynomialSolver::<F>::new().solve(equation, &unknown)
        else {
            return vec![unsolved()];
        };

        let mut branches = Vec::new();
        for root in roots {
            let at_root = ideal
                .basis()
                .iter()
                .cloned()
                .map(|g| RingExpr::from(g).substituted(unknown.clone(), &root).into())
                .collect();
            for mut branch in Self::branches(at_root) {
                branch.values.insert(unknown.clone(), root.clone());
                branches.push(branch);
            }
        }
        branches
    }
}

impl<F> Branch<F>
where
    F: Field,
    PolynomialRing<F>: UniqueFactorizationDomain<Domain = Polynomial<F>>,
{
    /// The branch as a set of tuples of values of `unknowns`, its
    /// parameters named apart from the symbols of `system`.
    fn into_solution_set(
        self,
        system: &System<RingExpr<F>>,
        unknowns: &[Symbol<F::Domain>],
    ) -> SystemSolutionSet<RingExpr<F>> {
        if !self.rest.is_empty() {
            let determined = self
                .values
                .into_iter()
                .map(|(unknown, value)| Polynomial::from(unknown) + -Polynomial::from(value));
            let basis =
                PolynomialIdeal::<F, Lex>::generated_by(self.rest.into_iter().chain(determined));
            let zero = || RingExpr::Const(F::zero());
            return SystemSolutionSet::Condition(System::new(
                basis
                    .basis()
                    .iter()
                    .cloned()
                    .map(|g| Equation::new(g.into_expr(), zero()))
                    .collect(),
            ));
        }
        let free = unknowns
            .iter()
            .filter(|unknown| !self.values.contains_key(unknown))
            .count();
        let parameters = system.fresh_parameters(unknowns, free);
        let mut unused = parameters.iter();
        let values = unknowns
            .iter()
            .map(|unknown| match self.values.get(unknown) {
                Some(value) => value.clone(),
                None => Polynomial::from(unused.next().expect("one per free unknown").clone())
                    .into_expr(),
            })
            .collect();
        SystemSolutionSet::Family { values, parameters }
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

        let mut parts: Vec<_> = Self::branches(polynomials)
            .into_iter()
            .map(|branch| branch.into_solution_set(&system, unknowns))
            .collect();
        match parts.len() {
            0 => SystemSolutionSet::Empty,
            1 => parts.remove(0),
            _ => SystemSolutionSet::Union(parts),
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

    /// The points of `F_5^n` in a solution set, a condition contributing
    /// the points that satisfy it.
    fn points(
        set: SystemSolutionSet<RingExpr<F5>>,
        unknowns: &[Symbol<<F5 as eqn_algebra::ring::SemiRing>::Domain>],
    ) -> Vec<Point<F5>> {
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
            SystemSolutionSet::Union(sets) => sets
                .into_iter()
                .flat_map(|set| points(set, unknowns))
                .collect(),
            SystemSolutionSet::Condition(condition) => tuples(unknowns.len())
                .into_iter()
                .filter(|point| satisfies(&condition, unknowns, point))
                .collect(),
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
        let solved = system.solve_for(&unknowns, &PolynomialSystemSolver::<F5>::new());
        let mut solved = points(solved, &unknowns);

        let key = |point: &Point<F5>| format!("{point:?}");
        expected.sort_by_key(key);
        solved.sort_by_key(key);
        assert_eq!(solved, expected, "{src}");
    }

    /// The polynomials `lhs - rhs` of the equations of a condition.
    fn condition<R: CommutativeRing>(set: SystemSolutionSet<RingExpr<R>>) -> Vec<Polynomial<R>> {
        let SystemSolutionSet::Condition(system) = set else {
            panic!("a condition was expected");
        };
        system
            .equations
            .into_iter()
            .map(Polynomial::of_equation)
            .collect()
    }

    fn polynomials<const N: usize>(sources: [&str; N]) -> [Polynomial<Rationals>; N] {
        sources.map(|src| expr::<Rationals>(src).into())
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
    fn a_curve_is_left_as_the_condition_of_its_equation() {
        let solved = system::<Rationals>("x^2 + y^2 = 1").solve_for(
            &symbols::<Rationals, 2>(["x", "y"]),
            &PolynomialSystemSolver::new(),
        );

        assert_eq!(condition(solved), polynomials(["x^2 + y^2 - 1"]));
    }

    #[test]
    fn the_condition_of_a_curve_is_its_lexicographic_basis() {
        let curve = system::<Rationals>("x*z = y^2; x^3 = z^2");
        let solved = curve.clone().solve_for(
            &symbols::<Rationals, 3>(["x", "y", "z"]),
            &PolynomialSystemSolver::new(),
        );

        let ideal = PolynomialIdeal::<Rationals, Lex>::generated_by(
            curve.equations.into_iter().map(Polynomial::of_equation),
        );
        assert_eq!(condition(solved), ideal.basis());
    }

    #[test]
    fn a_branch_that_is_a_curve_is_a_condition_beside_the_solved_branches() {
        let solved = system::<Rationals>("z^2 = 1; (z - 1)*(x^2 + y^2 - 1) = 0").solve_for(
            &symbols::<Rationals, 3>(["x", "y", "z"]),
            &PolynomialSystemSolver::new(),
        );

        let SystemSolutionSet::Union(parts) = solved else {
            panic!("two branches were expected");
        };
        let (plane, cylinder): (Vec<_>, Vec<_>) = parts
            .into_iter()
            .partition(|part| matches!(part, SystemSolutionSet::Family { .. }));
        assert_eq!(
            plane,
            [SystemSolutionSet::Family {
                values: vec![expr("t1"), expr("t2"), expr("1")],
                parameters: symbols::<Rationals, 2>(["t1", "t2"]).to_vec(),
            }]
        );
        let [cylinder] = cylinder.try_into().expect("one condition");
        assert_eq!(condition(cylinder), polynomials(["z + 1", "x^2 + y^2 - 1"]));
    }

    #[test]
    fn conditions_hold_exactly_on_the_points_the_solver_did_not_list() {
        assert_solves_exactly("x^2 + y^2 = 1", ["x", "y"]);
        assert_solves_exactly("z^2 = 1; (z - 1)*(x^2 + y^2 - 1) = 0", ["x", "y", "z"]);
        assert_solves_exactly(
            "z^2 = z; z*(x*y - 1) = 0; (z - 1)*(x - y) = 0",
            ["x", "y", "z"],
        );
        assert_solves_exactly("x*y = 0; y*z = 0", ["x", "y", "z"]);
    }

    #[test]
    fn simple_points_in_the_field_are_as_many_as_the_quotient_algebra_has_dimensions() {
        for (src, names) in [
            ("x^2 = 1; y^2 = 4", vec!["x", "y"]),
            ("x^2 + y^2 = 25; x - y = 1", vec!["x", "y"]),
            (
                "x + y + z = 6; x*y + y*z + z*x = 11; x*y*z = 6",
                vec!["x", "y", "z"],
            ),
            ("x*y = 2; y*z = 6; z*x = 3", vec!["x", "y", "z"]),
        ] {
            let system = system::<Rationals>(src);
            let unknowns: Vec<_> = names.into_iter().map(Symbol::new).collect();
            let dimension = PolynomialIdeal::<Rationals, DegRevLex>::generated_by(
                system
                    .equations
                    .iter()
                    .cloned()
                    .map(Polynomial::of_equation),
            )
            .standard_monomials()
            .map(|standard| standard.len());

            let found = match system.solve_for(&unknowns, &PolynomialSystemSolver::new()) {
                SystemSolutionSet::Union(parts) => parts.len(),
                _ => 1,
            };
            assert_eq!(Some(found), dimension, "{src}");
        }
    }

    #[test]
    fn three_quadrics_meet_in_two_rational_points_among_eight() {
        let solved = system::<Rationals>("x^2 + y + z = 3; x + y^2 + z = 3; x + y + z^2 = 3")
            .solve_for(
                &symbols::<Rationals, 3>(["x", "y", "z"]),
                &PolynomialSystemSolver::new(),
            );

        let point = |value| SystemSolutionSet::point(vec![expr(value); 3]);
        let SystemSolutionSet::Union(found) = solved else {
            panic!("two points were expected");
        };
        assert_eq!(found.len(), 2);
        assert!(found.contains(&point("1")));
        assert!(found.contains(&point("0 - 3")));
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
