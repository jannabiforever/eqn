//! Systems of linear equations, solved by elimination on the matrix of
//! coefficients of the unknowns: Gauss-Jordan over a field, and the
//! Euclidean algorithm on columns over a Euclidean domain.
//!
//! # Mental model
//!
//! A system of linear equations is a matrix `(A | b)`, and solving it is
//! row reduction. Over a field every nonzero entry is a pivot that can
//! clear its column. The solutions are then one particular solution plus
//! anything in the kernel of `A`, so the answer is a point, or a family
//! with one free parameter per column that found no pivot, or nothing.
//!
//! Over the integers a nonzero entry cannot always be cleared, since `2`
//! does not divide `3`. The Euclidean algorithm on the columns plays
//! the pivot's part: it reduces the matrix as far as gcds allow, and the
//! answer is again a particular solution plus a lattice of homogeneous ones.
//!
//! # Why this shape
//!
//! There are two solvers because there are two hypotheses, and each is
//! used where it holds. [`LinearSystemSolver`] needs a field, and
//! [`EuclideanLinearSystemSolver`] needs only division with remainder, so
//! a system over the integers is solved as a Diophantine one, with
//! integer parameters, and is not first mapped to the rationals where the
//! answer would be wrong.
//!
//! The right-hand sides may contain other symbols, but the coefficients of
//! the unknowns must be constants. A system that is consistent only
//! for some values of those symbols is returned as a condition.
//!
//! # Examples
//!
//! Over a field, a unique solution, and a system with a free unknown:
//!
//! ```
//! use eqn_algebra::number::{QAdd, QMul};
//! use eqn_algebra::ring::RingExpr;
//! use eqn_core::solver::System;
//! use eqn_core::symbol::Symbol;
//! use eqn_poly::linear_system::LinearSystemSolver;
//!
//! type Sys = System<RingExpr<(QAdd, QMul)>>;
//! let unknowns = [Symbol::new("x"), Symbol::new("y")];
//! let solver = LinearSystemSolver::new();
//!
//! let unique = "x + y = 3; x - y = 1".parse::<Sys>().unwrap();
//! assert_eq!(unique.solve_for(&unknowns, &solver).to_string(), "{(2, 1)}");
//!
//! let line = "x + y = 3; 2 x + 2 y = 6".parse::<Sys>().unwrap();
//! assert_eq!(
//!     line.solve_for(&unknowns, &solver).to_string(),
//!     "{(3 + -1*t1, t1) : t1}"
//! );
//! ```
//!
//! Over the integers, divisibility decides. `2 x + 4 y = 3` has no integer
//! solution, because `2` divides the left side and not the right, and
//! `2 x + 4 y = 6` has the family `(3 - 2 t, t)`:
//!
//! ```
//! use eqn_algebra::number::{ZAdd, ZMul};
//! use eqn_algebra::ring::RingExpr;
//! use eqn_core::solver::{System, SystemSolutionSet};
//! use eqn_core::symbol::Symbol;
//! use eqn_poly::linear_system::EuclideanLinearSystemSolver;
//!
//! type Sys = System<RingExpr<(ZAdd, ZMul)>>;
//! let unknowns = [Symbol::new("x"), Symbol::new("y")];
//! let solver = EuclideanLinearSystemSolver::new();
//!
//! let odd = "2 x + 4 y = 3".parse::<Sys>().unwrap();
//! assert_eq!(odd.solve_for(&unknowns, &solver), SystemSolutionSet::Empty);
//!
//! let even = "2 x + 4 y = 6".parse::<Sys>().unwrap();
//! assert_eq!(
//!     even.solve_for(&unknowns, &solver).to_string(),
//!     "{(3 + -2*t1, t1) : t1}"
//! );
//! ```
//!
//! # See also
//!
//! - [`crate::solver`]: one equation in one unknown.
//! - [`crate::polynomial_system`]: systems that are not linear.
//! - [`crate::congruence`]: linear and polynomial equations modulo `n`.
//! - `eqn_algebra::matrix`: the matrices and row operations used here.

use std::collections::BTreeMap;
use std::num::NonZeroUsize;

use eqn_algebra::field::Field;
use eqn_algebra::matrix::Matrix;
use eqn_algebra::ring::domain::EuclideanDomain;
use eqn_algebra::ring::{CommutativeRing, RingExpr};
use eqn_core::solver::{System, SystemSolutionSet, SystemSolver};
use eqn_core::symbol::Symbol;

use crate::{Polynomial, PolynomialRing};

/// The augmented matrix `(A | b)` of a linear system `A x = b`: `A` holds
/// constants, and `b` may depend on the symbols that are not unknowns.
type Augmented<F> = Matrix<PolynomialRing<F>>;

impl<R: CommutativeRing> Polynomial<R> {
    /// The row `(a_1, ..., a_n | b)` of the equation `self = 0` read as
    /// `a_1 x_1 + ... + a_n x_n = b`, or `None` when `self` is not of degree
    /// at most one in `unknowns` with constant coefficients.
    fn linear_row(self, unknowns: &[Symbol<R::Domain>]) -> Option<Vec<Self>> {
        let mut row = vec![Self::zero(); unknowns.len() + 1];
        for (monomial, coefficient) in self.into_terms() {
            let mut in_unknowns = unknowns
                .iter()
                .enumerate()
                .filter(|(_, unknown)| monomial.0.contains_key(unknown));
            let column = match (in_unknowns.next(), in_unknowns.next()) {
                (None, _) => {
                    let last = unknowns.len();
                    let term: Self = [(monomial, coefficient)].into_iter().collect();
                    row[last] = row[last].clone() + -term;
                    continue;
                }
                (Some((column, unknown)), None)
                    if monomial.0 == BTreeMap::from([(unknown.clone(), NonZeroUsize::MIN)]) =>
                {
                    column
                }
                _ => return None,
            };
            row[column] = row[column].clone() + Self::constant(coefficient);
        }
        Some(row)
    }
}

/// Solves systems of equations of degree at most one in the unknowns over a
/// field, when the coefficients of the unknowns are constants. The solution
/// set of `A x = b` is empty, or a translate of the kernel of `A`: a family
/// with one parameter per unknown that elimination leaves free. The right-hand
/// sides may depend on other symbols; when whether the system is consistent
/// depends on their values, or the system is not of this shape, it is
/// returned as a condition.
#[derive_where::derive_where(Default)]
pub struct LinearSystemSolver<F: Field> {
    _marker: std::marker::PhantomData<F>,
}

impl<F: Field> LinearSystemSolver<F> {
    /// The solver over `F`.
    pub fn new() -> Self {
        Self::default()
    }

    /// Brings `(A | b)` to reduced row echelon form in the columns of `A`
    /// and returns the pivot column of each of the leading rows.
    fn reduce(augmented: &mut Augmented<F>) -> Vec<usize> {
        let unknowns = augmented.col_count() - 1;
        let mut pivots = Vec::new();
        for column in 0..unknowns {
            let rank = pivots.len();
            let Some((row, pivot)) = (rank..augmented.row_count()).find_map(|row| {
                let entry = augmented.entry(row, column).as_constant()?;
                (*entry != F::zero()).then(|| (row, entry.clone()))
            }) else {
                continue;
            };
            augmented.swap_rows(rank, row);
            augmented.scale_row(rank, &Polynomial::constant(F::invert(pivot)));
            for other in (0..augmented.row_count()).filter(|&other| other != rank) {
                let factor = -augmented.entry(other, column).clone();
                augmented.add_scaled_row(other, &factor, rank);
            }
            pivots.push(column);
        }
        pivots
    }
}

impl<F: Field> SystemSolver for LinearSystemSolver<F> {
    type Expr = RingExpr<F>;

    fn solve(
        &self,
        system: System<Self::Expr>,
        unknowns: &[Symbol<F::Domain>],
    ) -> SystemSolutionSet<Self::Expr> {
        let Some(rows) = system
            .equations
            .iter()
            .cloned()
            .map(|equation| Polynomial::of_equation(equation).linear_row(unknowns))
            .collect::<Option<Vec<_>>>()
        else {
            return SystemSolutionSet::Condition(system);
        };
        let last = unknowns.len();
        let mut augmented = match rows.is_empty() {
            true => Augmented::<F>::zero(0, last + 1),
            false => Matrix::from_rows(rows),
        };
        let pivots = Self::reduce(&mut augmented);

        // NOTE: below the pivot rows `A` is zero, so each such row reads
        // `0 = b`.
        let residues = || {
            augmented.rows()[pivots.len()..]
                .iter()
                .map(|row| &row[last])
        };
        if residues().any(|b| b.as_constant().is_some_and(|b| *b != F::zero())) {
            return SystemSolutionSet::Empty;
        }
        if residues().any(|b| *b != Polynomial::zero()) {
            return SystemSolutionSet::Condition(system);
        }

        let free: Vec<usize> = (0..last)
            .filter(|column| !pivots.contains(column))
            .collect();
        let parameters = system.fresh_parameters(unknowns, free.len());
        let mut values = vec![Polynomial::zero(); last];
        for (&column, parameter) in free.iter().zip(&parameters) {
            values[column] = Polynomial::from(parameter.clone());
        }
        for (row, &pivot) in pivots.iter().enumerate() {
            values[pivot] = free.iter().zip(&parameters).fold(
                augmented.entry(row, last).clone(),
                |value, (&column, parameter)| {
                    let coefficient = augmented.entry(row, column).clone();
                    value + -(coefficient * Polynomial::from(parameter.clone()))
                },
            );
        }
        SystemSolutionSet::Family {
            values: values.into_iter().map(Polynomial::into_expr).collect(),
            parameters,
        }
    }
}

/// Solves systems of equations of degree at most one in the unknowns over a
/// Euclidean domain, when the coefficients of the unknowns are constants:
/// linear Diophantine systems when the domain is the integers. The solution
/// set of `A x = b` is empty, or a translate of the lattice of solutions of
/// `A x = 0`: a family with one parameter per generator of that lattice.
/// The right-hand sides may depend on other symbols; when whether the
/// system has a solution depends on their values, or the system is not of
/// this shape, it is returned as a condition.
#[derive_where::derive_where(Default)]
pub struct EuclideanLinearSystemSolver<R: EuclideanDomain> {
    _marker: std::marker::PhantomData<R>,
}

impl<R: EuclideanDomain> EuclideanLinearSystemSolver<R> {
    /// The solver over `R`.
    pub fn new() -> Self {
        Self::default()
    }

    /// The set a solver returns when `0 = residue` is the obstruction: no
    /// solution when the nonzero `residue` is a constant, and a condition
    /// when it depends on the other symbols.
    fn obstructed(
        residue: &Polynomial<R>,
        system: System<RingExpr<R>>,
    ) -> SystemSolutionSet<RingExpr<R>> {
        match residue.as_constant() {
            Some(_) => SystemSolutionSet::Empty,
            None => SystemSolutionSet::Condition(system),
        }
    }
}

impl<R: EuclideanDomain> SystemSolver for EuclideanLinearSystemSolver<R> {
    type Expr = RingExpr<R>;

    fn solve(
        &self,
        system: System<Self::Expr>,
        unknowns: &[Symbol<R::Domain>],
    ) -> SystemSolutionSet<Self::Expr> {
        let Some(rows) = system
            .equations
            .iter()
            .cloned()
            .map(|equation| Polynomial::of_equation(equation).linear_row(unknowns))
            .collect::<Option<Vec<_>>>()
        else {
            return SystemSolutionSet::Condition(system);
        };
        let (equations, last) = (rows.len(), unknowns.len());

        // NOTE: row operations on `(A^T | I)` are column operations on `A`.
        // They end at `(H^T | V^T)` with `V` invertible and `H = A V` in
        // column echelon form, so `A x = b` is `H y = b` with `x = V y`,
        // which substitution solves from the first equation down.
        let mut reduced: Matrix<R> = (0..last)
            .map(|column| {
                rows.iter()
                    .map(|row| row[column].as_constant().cloned())
                    .collect::<Option<Vec<_>>>()
            })
            .collect::<Option<Vec<_>>>()
            .map(Matrix::from_rows)
            .filter(|transposed| transposed.row_count() > 0)
            .unwrap_or_else(|| Matrix::zero(last, equations))
            .augment(Matrix::identity(last));
        let pivots = reduced.echelon_rows(equations);

        let mut images: Vec<Polynomial<R>> = Vec::new();
        for (equation, row) in rows.iter().enumerate() {
            let residue =
                images
                    .iter()
                    .enumerate()
                    .fold(row[last].clone(), |residue, (generator, image)| {
                        let coefficient = reduced.entry(generator, equation).clone();
                        residue + -(Polynomial::constant(coefficient) * image.clone())
                    });
            if pivots.get(images.len()) == Some(&equation) {
                let pivot = reduced.entry(images.len(), equation);
                match residue.clone().checked_scalar_div(pivot) {
                    Some(image) => images.push(image),
                    None => return Self::obstructed(&residue, system),
                }
            } else if residue != Polynomial::zero() {
                return Self::obstructed(&residue, system);
            }
        }

        let parameters = system.fresh_parameters(unknowns, last - pivots.len());
        images.extend(parameters.iter().cloned().map(Polynomial::from));
        let values = (0..last)
            .map(|unknown| {
                images
                    .iter()
                    .enumerate()
                    .fold(Polynomial::zero(), |value, (generator, image)| {
                        let coefficient = reduced.entry(generator, equations + unknown).clone();
                        value + Polynomial::constant(coefficient) * image.clone()
                    })
                    .into_expr()
            })
            .collect();
        SystemSolutionSet::Family { values, parameters }
    }
}

#[cfg(test)]
mod tests {
    use eqn_algebra::field::PrimeField;
    use eqn_algebra::number::{QAdd, QMul, ZAdd, ZMul};
    use eqn_algebra::ring::rewriter::CommutativeRingRewriter;
    use eqn_algebra::ring::{CommutativeRing, RingElem};
    use eqn_core::rewriter::Expression;
    use eqn_core::set::Z;
    use eqn_core::solver::Equation;
    use eqn_parser::FromLiteral;

    use super::*;

    type Integers = (ZAdd, ZMul);
    type Rationals = (QAdd, QMul);
    type F5 = PrimeField<5>;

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

    /// Whether every equation holds as an identity of polynomials.
    fn holds<R: CommutativeRing>(system: &System<RingExpr<R>>) -> bool {
        system
            .equations
            .iter()
            .all(|equation| Polynomial::of_equation(equation.clone()) == Polynomial::zero())
    }

    /// The system with each of `symbols` replaced by the matching value.
    fn at<R: CommutativeRing>(
        system: &System<RingExpr<R>>,
        symbols: &[Symbol<R::Domain>],
        values: &[RingExpr<R>],
    ) -> System<RingExpr<R>> {
        symbols
            .iter()
            .zip(values)
            .fold(system.clone(), |system, (symbol, value)| {
                system.substituted(symbol.clone(), value)
            })
    }

    /// Every tuple of `length` elements of `elements`.
    fn tuples<T: Clone>(elements: &[T], length: usize) -> Vec<Vec<T>> {
        (0..length).fold(vec![Vec::new()], |tuples, _| {
            tuples
                .into_iter()
                .flat_map(|tuple| {
                    elements.iter().map(move |element| {
                        let mut longer = tuple.clone();
                        longer.push(element.clone());
                        longer
                    })
                })
                .collect()
        })
    }

    /// Checks, over `F_5`, that the tuples the solver describes are exactly
    /// the tuples that satisfy the system.
    fn assert_solves_exactly<S, const N: usize>(solver: &S, src: &str, names: [&str; N])
    where
        S: SystemSolver<Expr = RingExpr<F5>>,
    {
        let system = system::<F5>(src);
        let unknowns = symbols::<F5, N>(names);
        let elements: Vec<RingExpr<F5>> = (0..5)
            .map(|value| RingExpr::Const(RingElem::<F5>::new(value)))
            .collect();
        let mut expected: Vec<_> = tuples(&elements, N)
            .into_iter()
            .filter(|tuple| holds(&at(&system, &unknowns, tuple)))
            .collect();

        let mut solved = match system.clone().solve_for(&unknowns, solver) {
            SystemSolutionSet::Empty => Vec::new(),
            SystemSolutionSet::Family { values, parameters } => tuples(&elements, parameters.len())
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
                        .collect::<Vec<_>>()
                })
                .collect(),
            other => panic!("`{src}` was not solved: {other:?}"),
        };

        let key = |tuple: &Vec<RingExpr<F5>>| format!("{tuple:?}");
        expected.sort_by_key(key);
        solved.sort_by_key(key);
        assert_eq!(solved, expected, "{src}");
    }

    #[test]
    fn two_independent_equations_in_two_unknowns_have_one_solution() {
        let solved = system::<Rationals>("x + y = 3; x - y = 1").solve_for(
            &symbols::<Rationals, 2>(["x", "y"]),
            &LinearSystemSolver::new(),
        );

        assert_eq!(solved, SystemSolutionSet::point(vec![expr("2"), expr("1")]));
    }

    #[test]
    fn an_underdetermined_system_is_a_family_that_satisfies_it() {
        let system = system::<Rationals>("x + 2*y - z = 1; 2*x + 4*y + z = 5");
        let unknowns = symbols::<Rationals, 3>(["x", "y", "z"]);
        let SystemSolutionSet::Family { values, parameters } = system
            .clone()
            .solve_for(&unknowns, &LinearSystemSolver::new())
        else {
            panic!("the system was not solved");
        };

        assert_eq!(parameters.len(), 1);
        assert!(holds(&at(&system, &unknowns, &values)));
    }

    #[test]
    fn solution_sets_of_systems_print_in_braces() {
        let unknowns = symbols::<Rationals, 2>(["x", "y"]);
        let solve =
            |src: &str| system::<Rationals>(src).solve_for(&unknowns, &LinearSystemSolver::new());
        let point = solve("x + y = 3; x - y = 1");
        let line = solve("x + y = 3");

        assert_eq!(point.to_string(), "{(2, 1)}");
        assert_eq!(line.to_string(), "{(3 + -1*t1, t1) : t1}");
        assert_eq!(solve("x + y = 1; 2*x + 2*y = 3").to_string(), "{}");
        assert_eq!(solve("x*y = 1").to_string(), "{x*y = 1}");
        assert_eq!(
            SystemSolutionSet::Union(vec![point, line]).to_string(),
            "{(2, 1)} or {(3 + -1*t1, t1) : t1}"
        );
    }

    #[test]
    fn contradictory_equations_have_no_solution() {
        let solved = system::<Rationals>("x + y = 1; 2*x + 2*y = 3").solve_for(
            &symbols::<Rationals, 2>(["x", "y"]),
            &LinearSystemSolver::new(),
        );

        assert_eq!(solved, SystemSolutionSet::Empty);
    }

    #[test]
    fn right_hand_sides_may_depend_on_other_symbols() {
        let system = system::<Rationals>("x + y = a; x - y = b");
        let unknowns = symbols::<Rationals, 2>(["x", "y"]);
        let SystemSolutionSet::Family { values, parameters } = system
            .clone()
            .solve_for(&unknowns, &LinearSystemSolver::new())
        else {
            panic!("the system was not solved");
        };

        assert!(parameters.is_empty());
        assert!(holds(&at(&system, &unknowns, &values)));
    }

    #[test]
    fn consistency_that_depends_on_other_symbols_is_a_condition() {
        let system = system::<Rationals>("x + y = a; 2*x + 2*y = b");

        assert_eq!(
            system.clone().solve_for(
                &symbols::<Rationals, 2>(["x", "y"]),
                &LinearSystemSolver::new()
            ),
            SystemSolutionSet::Condition(system)
        );
    }

    #[test]
    fn a_system_that_is_not_linear_in_the_unknowns_is_a_condition() {
        for src in ["x*y = 1; x + y = 2", "x^2 = 4", "a*x = 1"] {
            let system = system::<Rationals>(src);
            assert_eq!(
                system.clone().solve_for(
                    &symbols::<Rationals, 2>(["x", "y"]),
                    &LinearSystemSolver::new()
                ),
                SystemSolutionSet::Condition(system)
            );
        }
    }

    #[test]
    fn parameters_do_not_reuse_symbols_of_the_system() {
        let system = system::<Rationals>("x + y = t1");
        let unknowns = symbols::<Rationals, 2>(["x", "y"]);
        let SystemSolutionSet::Family { values, parameters } = system
            .clone()
            .solve_for(&unknowns, &LinearSystemSolver::new())
        else {
            panic!("the system was not solved");
        };

        assert_eq!(parameters, vec![Symbol::new("t2")]);
        assert!(holds(&at(&system, &unknowns, &values)));
    }

    /// Systems in `x`, `y`, `z` that cover one solution, families,
    /// redundancy, inconsistency and no constraint at all.
    const SYSTEMS: [&str; 8] = [
        "x + y = 3; x - y = 1",
        "x + 2*y + 3*z = 4",
        "x + y + z = 1; 2*x + 2*y + 2*z = 2",
        "x + y = 1; x + y = 2",
        "2*x + 3*y = 1; 4*x + y = 2; x + z = 0",
        "x = x",
        "0 = 1",
        "",
    ];

    #[test]
    fn the_family_is_exactly_the_solution_set_over_a_finite_field() {
        for src in SYSTEMS {
            assert_solves_exactly(&LinearSystemSolver::new(), src, ["x", "y", "z"]);
        }
    }

    #[test]
    fn column_reduction_agrees_with_brute_force_over_a_finite_field() {
        for src in SYSTEMS {
            assert_solves_exactly(&EuclideanLinearSystemSolver::new(), src, ["x", "y", "z"]);
        }
    }

    fn integer(value: i64) -> RingExpr<Integers> {
        RingExpr::Const(Z::from(value))
    }

    /// Checks, over the integers, that the family satisfies the system
    /// identically and reaches every solution in a box around the origin.
    fn assert_solves_integers<const N: usize>(src: &str, names: [&str; N]) {
        let system = system::<Integers>(src);
        let unknowns = symbols::<Integers, N>(names);
        let SystemSolutionSet::Family { values, parameters } = system
            .clone()
            .solve_for(&unknowns, &EuclideanLinearSystemSolver::new())
        else {
            panic!("`{src}` was not solved");
        };
        assert!(holds(&at(&system, &unknowns, &values)), "{src}");

        let reached: Vec<Vec<RingExpr<Integers>>> = tuples(
            &(-40..=40).map(integer).collect::<Vec<_>>(),
            parameters.len(),
        )
        .into_iter()
        .map(|choice| {
            at(
                &System::new(
                    values
                        .iter()
                        .cloned()
                        .map(|value| Equation::new(value, integer(0)))
                        .collect(),
                ),
                &parameters,
                &choice,
            )
            .equations
            .into_iter()
            .map(|equation| equation.lhs.rewrite(&CommutativeRingRewriter::new()))
            .collect()
        })
        .collect();
        for tuple in tuples(&(-4..=4).map(integer).collect::<Vec<_>>(), N) {
            if holds(&at(&system, &unknowns, &tuple)) {
                assert!(reached.contains(&tuple), "{src} misses {tuple:?}");
            }
        }
    }

    #[test]
    fn integer_families_reach_every_integer_solution() {
        for src in [
            "2*x + 3*y = 1",
            "6*x + 10*y + 15*z = 1",
            "x + y + z = 0; x - y = 2",
            "4*x + 6*y = 2; 2*x + 3*y = 1",
            "3*x = 6; y - z = 1",
        ] {
            assert_solves_integers(src, ["x", "y", "z"]);
        }
    }

    #[test]
    fn an_integer_system_without_integer_solutions_is_empty() {
        for src in [
            "2*x = 1",
            "2*x + 4*y = 1",
            "x + y = 1; x - y = 0",
            "x = 1; x = 2",
        ] {
            assert_eq!(
                system::<Integers>(src).solve_for(
                    &symbols::<Integers, 2>(["x", "y"]),
                    &EuclideanLinearSystemSolver::new()
                ),
                SystemSolutionSet::Empty,
                "{src}"
            );
        }
    }

    #[test]
    fn divisibility_that_depends_on_other_symbols_is_a_condition() {
        for src in ["2*x = a", "x + y = a; x - y = b", "x = a; x = b"] {
            let system = system::<Integers>(src);
            assert_eq!(
                system.clone().solve_for(
                    &symbols::<Integers, 2>(["x", "y"]),
                    &EuclideanLinearSystemSolver::new()
                ),
                SystemSolutionSet::Condition(system),
                "{src}"
            );
        }
    }

    #[test]
    fn a_unimodular_integer_system_is_solved_for_any_right_hand_side() {
        let system = system::<Integers>("x + y = a; x + 2*y = b");
        let unknowns = symbols::<Integers, 2>(["x", "y"]);
        let SystemSolutionSet::Family { values, parameters } = system
            .clone()
            .solve_for(&unknowns, &EuclideanLinearSystemSolver::new())
        else {
            panic!("the system was not solved");
        };

        assert!(parameters.is_empty());
        assert!(holds(&at(&system, &unknowns, &values)));
    }
}
