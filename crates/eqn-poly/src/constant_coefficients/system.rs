//! Systems `y' = A y` of linear differential equations with a constant
//! matrix `A`.
//!
//! # Mental model
//!
//! For one equation `y' = a y` the solution is `e^{a x}`. For a system the
//! role of `a` is taken by the eigenvalues of `A`, and of the number `1`
//! by the eigenvectors: if `A v = r v` then `y = e^{r x} v` solves the system.
//! When `A` lacks enough eigenvectors for a repeated eigenvalue, the
//! generalized eigenvectors supply the rest, with polynomial coefficients
//! multiplying `e^{r x}`, the same way a repeated root of the characteristic
//! polynomial gives `x e^{r x}` for one equation.
//!
//! # Why this shape
//!
//! This is the same theory as the single equation of higher order, with a
//! matrix in place of an operator, and it is set out in the same terms: a
//! characteristic polynomial, its roots in a field, a basis that says whether
//! it is complete, and the choice of constants as a type, where the rationals
//! may miss the eigenvalues and the algebraic numbers cannot.
//!
//! A solution is a vector of polynomials times one exponential, so what is
//! returned can be checked by differentiating, and the values at zero of a
//! basis are what an initial condition is matched against.
//!
//! # Examples
//!
//! An upper triangular matrix has its diagonal as eigenvalues. Here the
//! solutions are `e^x (1, 0)` and `e^{2 x} (1, 1)`:
//!
//! ```
//! use eqn_algebra::field::fraction::Fraction;
//! use eqn_algebra::number::{Q, QAdd, QMul};
//! use eqn_core::quotient::Quotient;
//! use eqn_core::set::Z;
//!
//! type Rationals = (QAdd, QMul);
//!
//! fn q(n: i64) -> Q {
//!     Quotient::new(Fraction::integral(Z::from(n)))
//! }
//! use eqn_algebra::matrix::Matrix;
//! use eqn_poly::constant_coefficients::system::ExponentialVectorSolutions;
//!
//! let a = Matrix::<Rationals>::from_rows(vec![vec![q(1), q(1)], vec![q(0), q(2)]]);
//! let solutions = ExponentialVectorSolutions::of_rational(&a);
//!
//! assert!(solutions.is_complete());
//! assert_eq!(
//!     solutions.functions("x").to_string(),
//!     "{exp(x)*[1, 0], exp(2*x)*[1, 1]}"
//! );
//! ```
//!
//! A rotation has no real eigenvalues. Over the rationals the answer is
//! incomplete, and over the algebraic numbers it is the pair of complex
//! exponentials:
//!
//! ```
//! use eqn_algebra::field::fraction::Fraction;
//! use eqn_algebra::number::{Q, QAdd, QMul};
//! use eqn_core::quotient::Quotient;
//! use eqn_core::set::Z;
//!
//! type Rationals = (QAdd, QMul);
//!
//! fn q(n: i64) -> Q {
//!     Quotient::new(Fraction::integral(Z::from(n)))
//! }
//! use eqn_algebra::matrix::Matrix;
//! use eqn_poly::constant_coefficients::system::ExponentialVectorSolutions;
//!
//! let rotation = Matrix::<Rationals>::from_rows(vec![vec![q(0), q(1)], vec![q(-1), q(0)]]);
//!
//! assert!(!ExponentialVectorSolutions::of(&rotation).is_complete());
//!
//! let complete = ExponentialVectorSolutions::of_rational(&rotation);
//! assert!(complete.is_complete());
//! assert_eq!(
//!     complete.functions("x").to_string(),
//!     "{exp(-i*x)*[i, 1], exp(i*x)*[-i, 1]}"
//! );
//! ```
//!
//! # See also
//!
//! - [`super`]: the higher-order equation in one unknown.
//! - [`crate::algebraic`]: the field the eigenvalues are completed in.
//! - `eqn_algebra::matrix`: the matrices and their kernels.

use std::fmt;
use std::ops::Mul;

use eqn_algebra::field::Field;
use eqn_algebra::matrix::Matrix;
use eqn_algebra::number::{QAdd, QMul};
use eqn_algebra::ring::RingElem;

use super::ExponentialMonomial;
use crate::algebraic::{Algebraic, AlgebraicNumbers};
use crate::factor::FactorableField;
use crate::univariate::{Univariate, UnivariateRing};

impl<F: Field> Univariate<F> {
    /// The characteristic polynomial `\det(x I - A)` of a square matrix
    /// `A`: monic, of the degree of the size of `A`, with the eigenvalues
    /// of `A` as its roots.
    ///
    /// # Panics
    ///
    /// If `matrix` is not square.
    pub fn characteristic_of(matrix: &Matrix<F>) -> Self {
        let size = matrix.row_count();
        assert_eq!(
            size,
            matrix.col_count(),
            "a characteristic polynomial belongs to a square matrix"
        );
        let rows = matrix.rows().iter().enumerate();
        let pencil = rows.map(|(i, row)| {
            let entries = row.iter().enumerate();
            entries
                .map(|(j, a)| {
                    let constant = Self::constant(F::negate(a.clone()));
                    if i == j {
                        Self::x() + constant
                    } else {
                        constant
                    }
                })
                .collect()
        });
        let mut pencil = Matrix::<UnivariateRing<F>>::from_rows(pencil.collect());
        // NOTE: the row operations of the echelon form keep the
        // determinant up to its sign, and the determinant is monic.
        pencil.echelon_rows(size);
        let diagonal = (0..size).map(|i| pencil.entry(i, i).clone());
        diagonal.fold(Self::one(), Mul::mul).monic()
    }
}

/// A vector of functions `e^{r x} (p_1(x), ..., p_n(x))` with the rate `r`
/// in a field `F` and the components `p_i` in `F[x]`.
#[derive_where::derive_where(Clone, Debug, Eq, PartialEq; RingElem<F>)]
pub struct ExponentialVector<F: Field> {
    /// The rate `r`.
    pub rate: RingElem<F>,
    /// The polynomials `p_1, ..., p_n`.
    pub components: Vec<Univariate<F>>,
}

impl<F: Field> ExponentialVector<F> {
    /// Whether every entry of `matrix` is zero.
    fn vanishes(matrix: &Matrix<F>) -> bool {
        matrix.rows().iter().flatten().all(|a| *a == F::zero())
    }

    /// `e^{r x} \sum_j (x^j / j!) N^j v` for `N = A - r` and a vector `v`
    /// that a power of `N` annihilates, which solves `y' = A y`. `None`
    /// when a factorial of the sum is zero in `F`.
    fn of_generalized_eigenvector(
        nilpotent: &Matrix<F>,
        rate: RingElem<F>,
        vector: Vec<RingElem<F>>,
    ) -> Option<Self> {
        let mut components = vec![Vec::new(); vector.len()];
        let mut term = Matrix::<F>::from_rows(vector.into_iter().map(|a| vec![a]).collect());
        for j in 1.. {
            for (component, row) in components.iter_mut().zip(term.rows()) {
                component.push(row[0].clone());
            }
            term = nilpotent * &term;
            if Self::vanishes(&term) {
                break;
            }
            let inverse = Univariate::<F>::reciprocal_of_integer(j)?;
            for i in 0..term.row_count() {
                term.scale_row(i, &inverse);
            }
        }
        Some(Self {
            rate,
            components: components.into_iter().map(Univariate::new).collect(),
        })
    }

    /// `(p_1(0), ..., p_n(0))`, the value of the vector at zero.
    pub fn at_zero(&self) -> Vec<RingElem<F>> {
        let components = self.components.iter();
        components.map(|p| p.eval(F::zero())).collect()
    }
}

/// A space of solutions of a system `y' = A y` of `dimension` equations
/// with a constant matrix `A`, which is the dimension of the space of all
/// its solutions. `basis` is linearly independent, and it spans all of
/// them exactly when it has `dimension` elements.
#[derive_where::derive_where(Clone, Debug, Eq, PartialEq; RingElem<F>)]
pub struct ExponentialVectorSolutions<F: Field> {
    /// Independent solutions.
    pub basis: Vec<ExponentialVector<F>>,
    /// The dimension of the space of all solutions.
    pub dimension: usize,
}

impl<F: Field> ExponentialVectorSolutions<F> {
    /// Whether `basis` spans every solution.
    pub fn is_complete(&self) -> bool {
        self.basis.len() == self.dimension
    }

    /// The solutions of `y' = A y` that the generalized eigenspaces of
    /// the given eigenvalues of `A` hold: for an eigenvalue `r` of the
    /// multiplicity `m` and each `v` of a basis of the kernel of
    /// `(A - r)^m`, the solution with the value `v` at zero.
    fn of_eigenvalues(matrix: &Matrix<F>, eigenvalues: Vec<(RingElem<F>, usize)>) -> Self {
        let dimension = matrix.row_count();
        let mut basis = Vec::new();
        for (rate, multiplicity) in eigenvalues {
            let mut nilpotent = matrix.clone();
            for i in 0..dimension {
                let entry = nilpotent.entry_mut(i, i);
                *entry = F::add(entry.clone(), F::negate(rate.clone()));
            }
            let power = (1..multiplicity).fold(nilpotent.clone(), |p, _| &p * &nilpotent);
            basis.extend(power.kernel().into_iter().filter_map(|vector| {
                ExponentialVector::of_generalized_eigenvector(&nilpotent, rate.clone(), vector)
            }));
        }
        Self { basis, dimension }
    }

    /// The basis as vectors of functions of `variable`, written
    /// `{exp(2*x)*[1, 0], exp(2*x)*[x, 1]}`, with `...` in the place of
    /// the solutions that are left undetermined.
    pub fn functions<'a>(&'a self, variable: &'a str) -> ExponentialVectorFunctions<'a, F> {
        ExponentialVectorFunctions {
            solutions: self,
            variable,
        }
    }
}

impl<F: FactorableField> ExponentialVectorSolutions<F> {
    /// The solutions of `y' = A y` for a square matrix `A` over `F`: for
    /// each eigenvalue `r` of `A` in `F`, of the multiplicity `m`, the
    /// `m` solutions `e^{r x} \sum_j (x^j / j!) (A - r)^j v` with `v` in a
    /// basis of the kernel of `(A - r)^m`. The basis is complete when the
    /// characteristic polynomial of `A` splits over `F` and `F` has the
    /// characteristic zero.
    ///
    /// # Panics
    ///
    /// If `matrix` is not square.
    pub fn of(matrix: &Matrix<F>) -> Self {
        let eigenvalues = Univariate::characteristic_of(matrix).roots_in_the_field();
        Self::of_eigenvalues(matrix, eigenvalues)
    }
}

impl ExponentialVectorSolutions<AlgebraicNumbers> {
    /// All the solutions of `y' = A y` for a square matrix `A` of
    /// rationals: for each complex eigenvalue `r` of `A`, as an algebraic
    /// number, of the multiplicity `m`, the `m` solutions
    /// `e^{r x} \sum_j (x^j / j!) (A - r)^j v` with `v` in a basis of the
    /// kernel of `(A - r)^m`. The basis is complete.
    ///
    /// # Panics
    ///
    /// If `matrix` is not square.
    pub fn of_rational(matrix: &Matrix<(QAdd, QMul)>) -> Self {
        let characteristic = Univariate::characteristic_of(matrix);
        let eigenvalues = Algebraic::roots_with_multiplicities_of(&characteristic);
        let rows = matrix.rows().iter().cloned();
        let rows = rows.map(|row| row.into_iter().map(Algebraic::from).collect());
        Self::of_eigenvalues(&Matrix::from_rows(rows.collect()), eigenvalues)
    }
}

/// The basis of an [`ExponentialVectorSolutions`] read as vectors of
/// functions of a variable.
#[derive_where::derive_where(Clone, Debug; RingElem<F>)]
pub struct ExponentialVectorFunctions<'a, F: Field> {
    solutions: &'a ExponentialVectorSolutions<F>,
    variable: &'a str,
}

impl<F: Field> ExponentialVector<F>
where
    RingElem<F>: fmt::Display,
{
    /// `e^{r x} [p_1(x), ..., p_n(x)]` in the variable `x`, without an
    /// exponential that is one.
    fn function(&self, variable: &str) -> String {
        let components: Vec<String> = self
            .components
            .iter()
            .map(|p| p.written_in(variable))
            .collect();
        let vector = format!("[{}]", components.join(", "));
        let exponential = ExponentialMonomial::<F> {
            degree: 0,
            rate: self.rate.clone(),
        };
        match exponential.function(variable).as_str() {
            "1" => vector,
            exponential => format!("{exponential}*{vector}"),
        }
    }
}

impl<F: Field> fmt::Display for ExponentialVectorFunctions<'_, F>
where
    RingElem<F>: fmt::Display,
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let basis = self.solutions.basis.iter();
        let rest = (!self.solutions.is_complete()).then(|| "...".to_owned());
        let elements: Vec<String> = basis
            .map(|vector| vector.function(self.variable))
            .chain(rest)
            .collect();
        write!(f, "{{{}}}", elements.join(", "))
    }
}

#[cfg(test)]
mod tests {
    use eqn_algebra::field::fraction::Fraction;
    use eqn_algebra::number::Q;
    use eqn_algebra::ring::SemiRing;
    use eqn_core::quotient::Quotient;
    use eqn_core::set::Z;

    use super::*;

    type Rationals = (QAdd, QMul);

    fn rational(n: i64) -> Q {
        Quotient::new(Fraction::integral(Z::from(n)))
    }

    fn matrix<const N: usize>(rows: [[i64; N]; N]) -> Matrix<Rationals> {
        let rows = rows.iter();
        Matrix::from_rows(
            rows.map(|row| row.iter().copied().map(rational).collect())
                .collect(),
        )
    }

    fn matrices() -> Vec<Matrix<Rationals>> {
        vec![
            matrix([[3]]),
            matrix([[2, 0], [0, -1]]),
            matrix([[2, 1], [0, 2]]),
            matrix([[1, 1], [4, 1]]),
            matrix([[0, 1], [-1, 0]]),
            matrix([[0, 0], [0, 0]]),
            matrix([[1, 1, 0], [0, 1, 1], [0, 0, 1]]),
            matrix([[2, 0, 0], [0, 2, 1], [0, 0, 2]]),
            matrix([[0, 1, 0], [0, 0, 1], [0, 0, 0]]),
            matrix([[4, -1, 2], [1, 2, 2], [0, 0, 3]]),
            matrix([[0, 1, 0], [-1, 0, 0], [0, 0, 5]]),
            matrix([[0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1], [-1, 0, -2, 0]]),
        ]
    }

    /// Whether `e^{r x} p` has the derivative `A e^{r x} p`, which is
    /// `p' + r p = A p` in each component.
    fn solves<F: Field>(matrix: &Matrix<F>, solution: &ExponentialVector<F>) -> bool {
        let rate = Univariate::constant(solution.rate.clone());
        let rows = matrix.rows().iter().zip(&solution.components);
        rows.into_iter().all(|(row, p)| {
            let entries = row.iter().zip(&solution.components);
            let image = entries.fold(Univariate::zero(), |sum, (a, q)| {
                sum + Univariate::constant(a.clone()) * q.clone()
            });
            p.clone().derive() + rate.clone() * p.clone() == image
        })
    }

    /// Whether the values at zero are linearly independent, which makes
    /// the solutions so.
    fn independent<F: Field>(solutions: &ExponentialVectorSolutions<F>) -> bool {
        let values = solutions.basis.iter().map(ExponentialVector::at_zero);
        let values = Matrix::<F>::from_rows(values.collect());
        values.transpose().kernel().is_empty()
    }

    #[test]
    fn every_matrix_is_a_root_of_its_characteristic_polynomial() {
        for matrix in matrices() {
            let size = matrix.row_count();
            let characteristic = Univariate::characteristic_of(&matrix);
            assert_eq!(characteristic.degree(), Some(size));
            assert_eq!(characteristic.leading(), Some(&Rationals::one()));
            let coefficients = characteristic.coefficients().iter().rev();
            let value = coefficients.fold(Matrix::<Rationals>::zero(size, size), |value, c| {
                let mut scalar = Matrix::<Rationals>::identity(size);
                (0..size).for_each(|i| scalar.scale_row(i, c));
                &value * &matrix + scalar
            });
            assert_eq!(value, Matrix::zero(size, size), "{matrix}");
        }
    }

    #[test]
    fn the_characteristic_polynomial_of_a_triangular_matrix_has_its_diagonal_as_roots() {
        let triangular = matrix([[2, 7, -1], [0, 2, 4], [0, 0, -3]]);
        let x = Univariate::<Rationals>::x;
        let factor = |root: i64| x() - Univariate::constant(rational(root));

        assert_eq!(
            Univariate::characteristic_of(&triangular),
            factor(2) * factor(2) * factor(-3)
        );
        assert_eq!(
            Univariate::characteristic_of(&Matrix::<Rationals>::zero(0, 0)),
            Univariate::one()
        );
    }

    #[test]
    fn every_solution_of_a_system_has_the_matrix_times_itself_as_derivative() {
        for matrix in matrices() {
            let solutions = ExponentialVectorSolutions::of(&matrix);
            assert_eq!(solutions.dimension, matrix.row_count());
            for solution in &solutions.basis {
                assert!(solves(&matrix, solution), "{matrix}: {solution:?}");
            }
            assert!(independent(&solutions), "{matrix}");
        }
    }

    #[test]
    fn the_solutions_of_a_system_are_complete_exactly_when_its_eigenvalues_are_rational() {
        let complete: Vec<bool> = matrices()
            .iter()
            .map(|matrix| ExponentialVectorSolutions::of(matrix).is_complete())
            .collect();

        assert_eq!(
            complete,
            [
                true, true, true, true, false, true, true, true, true, true, false, false
            ]
        );
    }

    #[test]
    fn the_algebraic_solutions_of_a_rational_system_are_a_complete_basis() {
        for matrix in matrices() {
            let solutions = ExponentialVectorSolutions::of_rational(&matrix);
            assert!(solutions.is_complete(), "{matrix}");
            let rows = matrix.rows().iter().cloned();
            let rows = rows.map(|row| row.into_iter().map(Algebraic::from).collect());
            let lifted = Matrix::<AlgebraicNumbers>::from_rows(rows.collect());
            for solution in &solutions.basis {
                assert!(solves(&lifted, solution), "{matrix}: {solution:?}");
            }
            assert!(independent(&solutions), "{matrix}");
        }
    }

    #[test]
    fn a_jordan_block_gives_a_chain_of_solutions_with_growing_degree() {
        let block = matrix([[2, 1, 0], [0, 2, 1], [0, 0, 2]]);
        let solutions = ExponentialVectorSolutions::of(&block);
        let mut degrees: Vec<Option<usize>> = solutions
            .basis
            .iter()
            .map(|solution| solution.components[0].degree())
            .collect();
        degrees.sort();

        assert_eq!(degrees, [Some(0), Some(1), Some(2)]);
        assert!(solutions.basis.iter().all(|s| s.rate == rational(2)));
    }

    #[test]
    fn solutions_of_systems_print_as_exponentials_times_vectors() {
        let printed = |index: usize| {
            ExponentialVectorSolutions::of(&matrices()[index])
                .functions("x")
                .to_string()
        };
        assert_eq!(printed(1), "{exp(2*x)*[1, 0], exp(-x)*[0, 1]}");
        assert_eq!(printed(2), "{exp(2*x)*[1, 0], exp(2*x)*[x, 1]}");
        assert_eq!(printed(4), "{...}");
        assert_eq!(printed(5), "{[1, 0], [0, 1]}");
        assert_eq!(printed(10), "{exp(5*x)*[0, 0, 1], ...}");
        let rotation = ExponentialVectorSolutions::of_rational(&matrices()[4]);
        assert_eq!(
            rotation.functions("t").to_string(),
            "{exp(-i*t)*[i, 1], exp(i*t)*[-i, 1]}"
        );
    }

    #[test]
    #[should_panic(expected = "square matrix")]
    fn a_matrix_that_is_not_square_has_no_characteristic_polynomial() {
        let wide = Matrix::<Rationals>::zero(1, 2);
        Univariate::characteristic_of(&wide);
    }
}
