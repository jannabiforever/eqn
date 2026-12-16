//! Systems of linear equations over a field, solved by Gauss-Jordan
//! elimination on the matrix of coefficients of the unknowns.

use std::collections::BTreeMap;
use std::num::NonZeroUsize;

use eqn_algebra::field::Field;
use eqn_algebra::matrix::Matrix;
use eqn_algebra::ring::RingExpr;
use eqn_core::solver::{System, SystemSolutionSet, SystemSolver};
use eqn_core::symbol::Symbol;

use crate::{Polynomial, PolynomialRing};

/// The augmented matrix `(A | b)` of a linear system `A x = b`: `A` holds
/// constants, and `b` may depend on the symbols that are not unknowns.
type Augmented<F> = Matrix<PolynomialRing<F>>;

impl<F: Field> Polynomial<F> {
    /// The row `(a_1, ..., a_n | b)` of the equation `self = 0` read as
    /// `a_1 x_1 + ... + a_n x_n = b`, or `None` when `self` is not of degree
    /// at most one in `unknowns` with constant coefficients.
    fn linear_row(self, unknowns: &[Symbol<F::Domain>]) -> Option<Vec<Self>> {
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

#[cfg(test)]
mod tests {
    use eqn_algebra::field::PrimeField;
    use eqn_algebra::number::{QAdd, QMul};
    use eqn_algebra::ring::rewriter::CommutativeRingRewriter;
    use eqn_algebra::ring::{CommutativeRing, RingElem};
    use eqn_core::rewriter::Expression;
    use eqn_parser::FromLiteral;

    use super::*;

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
    fn assert_solves_exactly<const N: usize>(src: &str, names: [&str; N]) {
        let system = system::<F5>(src);
        let unknowns = symbols::<F5, N>(names);
        let elements: Vec<RingExpr<F5>> = (0..5)
            .map(|value| RingExpr::Const(RingElem::<F5>::new(value)))
            .collect();
        let mut expected: Vec<_> = tuples(&elements, N)
            .into_iter()
            .filter(|tuple| holds(&at(&system, &unknowns, tuple)))
            .collect();

        let mut solved = match system
            .clone()
            .solve_for(&unknowns, &LinearSystemSolver::new())
        {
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

    #[test]
    fn the_family_is_exactly_the_solution_set_over_a_finite_field() {
        for (src, names) in [
            ("x + y = 3; x - y = 1", ["x", "y", "z"]),
            ("x + 2*y + 3*z = 4", ["x", "y", "z"]),
            ("x + y + z = 1; 2*x + 2*y + 2*z = 2", ["x", "y", "z"]),
            ("x + y = 1; x + y = 2", ["x", "y", "z"]),
            ("2*x + 3*y = 1; 4*x + y = 2; x + z = 0", ["x", "y", "z"]),
            ("x = x", ["x", "y", "z"]),
            ("0 = 1", ["x", "y", "z"]),
            ("", ["x", "y", "z"]),
        ] {
            assert_solves_exactly(src, names);
        }
    }
}
