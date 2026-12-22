use std::fmt;
use std::marker::PhantomData;
use std::ops::{Add, Mul, Neg};

use eqn_core::op::BinaryOperator;
use eqn_core::print::{Math, ToMath};
use eqn_core::set::Set;

use crate::field::Field;
use crate::matrix::Matrix;
use crate::module::{Module, ModuleElem, ModuleScalar};
use crate::ring::complex::{Complex, Complexes};
use crate::ring::{CommutativeRing, Ring, RingElem, SemiRing};

/// An `N \times N` matrix over a semiring, an element of `M_N(R)`.
#[derive_where::derive_where(Clone, Debug, Eq, PartialEq)]
pub struct SquareMatrix<R: SemiRing, const N: usize>(Matrix<R>);

impl<R: SemiRing, const N: usize> SquareMatrix<R, N> {
    /// The matrix with the given rows.
    pub fn from_rows(rows: [[RingElem<R>; N]; N]) -> Self {
        Self(Matrix::from_rows(rows.into_iter().map(Vec::from).collect()))
    }

    /// The matrix whose entries are all zero.
    pub fn zero() -> Self {
        Self(Matrix::zero(N, N))
    }

    /// The identity matrix.
    pub fn identity() -> Self {
        Self(Matrix::identity(N))
    }

    /// The matrix whose entry in row `i` and column `j` is `entry(i, j)`.
    pub fn from_fn(entry: impl Fn(usize, usize) -> RingElem<R>) -> Self {
        Self::from_rows(std::array::from_fn(|i| {
            std::array::from_fn(|j| entry(i, j))
        }))
    }

    /// The scalar matrix `c \cdot 1`, with `c` on the diagonal and zero
    /// elsewhere.
    pub fn scalar(c: RingElem<R>) -> Self {
        let mut matrix = Matrix::zero(N, N);
        for i in 0..N {
            *matrix.entry_mut(i, i) = c.clone();
        }
        Self(matrix)
    }

    /// The entry in row `i` and column `j`, both counted from zero.
    ///
    /// # Panics
    ///
    /// If `i` or `j` is not less than `N`.
    pub fn entry(&self, i: usize, j: usize) -> &RingElem<R> {
        self.0.entry(i, j)
    }

    /// The same matrix among the matrices of every shape.
    pub fn as_matrix(&self) -> &Matrix<R> {
        &self.0
    }

    /// The transpose.
    pub fn transpose(&self) -> Self {
        Self(self.0.transpose())
    }

    /// The trace, the sum of the diagonal entries.
    pub fn trace(&self) -> RingElem<R> {
        (0..N)
            .map(|i| self.entry(i, i).clone())
            .fold(R::zero(), R::add)
    }

    /// The matrix with `f` applied to every entry, over the semiring `S`.
    pub fn map<S: SemiRing>(&self, f: impl Fn(&RingElem<R>) -> RingElem<S>) -> SquareMatrix<S, N> {
        SquareMatrix(Matrix::from_rows(
            self.0
                .rows()
                .iter()
                .map(|row| row.iter().map(&f).collect())
                .collect(),
        ))
    }

    /// The image `self \cdot column` of a column of `R^N`.
    pub fn apply(&self, column: &[RingElem<R>; N]) -> [RingElem<R>; N] {
        std::array::from_fn(|i| {
            column
                .iter()
                .enumerate()
                .map(|(j, x)| R::multiply(self.entry(i, j).clone(), x.clone()))
                .fold(R::zero(), R::add)
        })
    }
}

impl<R: CommutativeRing, const N: usize> SquareMatrix<R, N> {
    /// The determinant `\sum_\sigma \operatorname{sgn}(\sigma) \prod_i a_{i
    /// \sigma(i)}`.
    ///
    /// It is computed without division, so it is defined over every
    /// commutative ring, by a sum over subsets of the columns: the cost is
    /// of order `2^N N` ring operations.
    pub fn determinant(&self) -> RingElem<R> {
        const {
            assert!(
                N < 28,
                "the determinant is summed over subsets of the columns"
            )
        };

        // NOTE: `partial[mask]` is the sum, over the ways to give the first
        // `mask.count_ones()` rows the columns in `mask`, of the signed
        // products of those entries. A column added below the used ones
        // contributes one inversion for each larger column already used.
        let mut partial: Vec<Option<RingElem<R>>> = vec![None; 1 << N];
        partial[0] = Some(R::one());
        for mask in 0..(1usize << N) {
            let Some(value) = partial[mask].clone() else {
                continue;
            };
            let row = mask.count_ones() as usize;
            for column in (0..N).filter(|column| mask & (1 << column) == 0) {
                let mut term = R::multiply(value.clone(), self.entry(row, column).clone());
                if (mask >> (column + 1)).count_ones() % 2 == 1 {
                    term = R::negate(term);
                }
                let target = &mut partial[mask | (1 << column)];
                *target = Some(match target.take() {
                    Some(sum) => R::add(sum, term),
                    None => term,
                });
            }
        }
        partial[(1 << N) - 1].take().unwrap_or_else(R::zero)
    }
}

impl<F: Field, const N: usize> SquareMatrix<F, N> {
    /// The inverse matrix, or `None` when the matrix is singular.
    pub fn inverse(&self) -> Option<Self> {
        let mut augmented = self.0.clone().augment(Matrix::identity(N));
        let pivots = augmented.reduce_rows();
        if !pivots.iter().take(N).copied().eq(0..N) {
            return None;
        }
        Some(Self(Matrix::from_rows(
            augmented
                .into_rows()
                .into_iter()
                .take(N)
                .map(|row| row[N..].to_vec())
                .collect(),
        )))
    }
}

impl<R: CommutativeRing, const N: usize> SquareMatrix<Complexes<R>, N> {
    /// The conjugate transpose, with every entry conjugated and the rows
    /// exchanged with the columns.
    pub fn adjoint(&self) -> Self {
        self.transpose()
            .map(|entry| Complex::conjugate(entry.clone()))
    }
}

impl<R: SemiRing, const N: usize> Set for SquareMatrix<R, N> {}

/// The rows in brackets, as a [`Matrix`] is written: `[[1, 2], [3, 4]]`.
impl<R: SemiRing, const N: usize> fmt::Display for SquareMatrix<R, N>
where
    RingElem<R>: fmt::Display,
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.0.fmt(f)
    }
}

/// The matrix by its rows, as a [`Matrix`] lowers.
impl<R: SemiRing, const N: usize> ToMath for SquareMatrix<R, N>
where
    RingElem<R>: fmt::Display,
{
    fn to_math(&self) -> Math {
        self.0.to_math()
    }
}

/// The sum, entry by entry.
impl<R: SemiRing, const N: usize> Add for SquareMatrix<R, N> {
    type Output = Self;

    fn add(self, other: Self) -> Self {
        Self(self.0 + other.0)
    }
}

/// The additive inverse, entry by entry.
impl<R: Ring, const N: usize> Neg for SquareMatrix<R, N> {
    type Output = Self;

    fn neg(self) -> Self {
        self.map(|entry| R::negate(entry.clone()))
    }
}

/// The matrix product.
impl<R: SemiRing, const N: usize> Mul for SquareMatrix<R, N> {
    type Output = Self;

    fn mul(self, other: Self) -> Self {
        Self(&self.0 * &other.0)
    }
}

/// Addition of `M_N(R)`.
#[derive(BinaryOperator)]
#[operator(
    domain = SquareMatrix<R, N>,
    symbol = R::ADD_SYMBOL,
    apply = Add::add,
    identity = SquareMatrix::zero(),
    inverse = Neg::neg,
    inverse_symbol = R::SUB_SYMBOL,
    associative,
    commutative
)]
pub struct SquareMatrixAdd<R: Ring, const N: usize>(PhantomData<R>);

/// Multiplication of `M_N(R)`, the matrix product.
#[derive(BinaryOperator)]
#[operator(
    domain = SquareMatrix<R, N>,
    symbol = R::MUL_SYMBOL,
    apply = Mul::mul,
    identity = SquareMatrix::identity(),
    associative
)]
pub struct SquareMatrixMul<R: Ring, const N: usize>(PhantomData<R>);

/// The ring `M_N(R)` of `N \times N` matrices over the ring `R`.
///
/// Over a commutative ring it is an algebra: a scalar acts on every entry.
///
/// # Mental model
///
/// Linear maps of `R^N` to itself, composed by multiplication. It is the
/// standard example of a ring that is not commutative, so it is a
/// concrete case for everything in the library that is careful about
/// order.
///
/// # Why this shape
///
/// The size `N` is part of the type, so the sum and the product of two
/// elements are always defined and the identity is a value, not a family
/// of them. That is what lets `M_N(R)` be a ring, and every ring-generic
/// rewriter apply to it.
///
/// # Examples
///
/// The ring laws are the ones of the structure, and commutativity is not
/// among them: `a b - b a` does not vanish, though it does for the
/// integers.
///
/// ```
/// use eqn_algebra::matrix::square::{MatrixRing, SquareMatrix};
/// use eqn_algebra::number::{ZAdd, ZMul};
/// use eqn_algebra::ring::{Ring, SemiRing};
/// use eqn_core::set::Z;
///
/// type M2 = MatrixRing<(ZAdd, ZMul), 2>;
///
/// let a = SquareMatrix::<(ZAdd, ZMul), 2>::from_rows([
///     [Z::from(1), Z::from(1)],
///     [Z::from(0), Z::from(1)],
/// ]);
/// let b = SquareMatrix::from_rows([[Z::from(1), Z::from(0)], [Z::from(1), Z::from(1)]]);
///
/// let ab = M2::multiply(a.clone(), b.clone());
/// let ba = M2::multiply(b, a);
/// assert_ne!(ab, ba);
/// assert_eq!(M2::add(ab, M2::negate(ba)).to_string(), "[[1, 0], [0, -1]]");
/// ```
///
/// and the commutative ring rewriter is refused, as the matrix ring does
/// not declare commutativity:
///
/// ```compile_fail,E0277
/// use eqn_algebra::matrix::square::MatrixRing;
/// use eqn_algebra::number::{ZAdd, ZMul};
/// use eqn_algebra::ring::CommutativeRing;
///
/// fn needs_commutative<R: CommutativeRing>() {}
/// needs_commutative::<MatrixRing<(ZAdd, ZMul), 2>>();
/// ```
///
/// # See also
///
/// [`Matrix`] for matrices of any shape.
pub struct MatrixRing<R: Ring, const N: usize>(PhantomData<R>);

impl<R: Ring, const N: usize> SemiRing for MatrixRing<R, N> {
    type Domain = SquareMatrix<R, N>;
    type Addition = SquareMatrixAdd<R, N>;
    type Multiplication = SquareMatrixMul<R, N>;
}

impl<R: CommutativeRing, const N: usize> Module for MatrixRing<R, N> {
    type Scalars = R;
    type Domain = SquareMatrix<R, N>;
    type Addition = SquareMatrixAdd<R, N>;

    fn scale(scalar: ModuleScalar<Self>, value: ModuleElem<Self>) -> ModuleElem<Self> {
        value.map(|entry| R::multiply(scalar.clone(), entry.clone()))
    }
}

#[cfg(test)]
mod tests {
    use eqn_core::set::Z;

    use super::*;
    use crate::algebra::Algebra;
    use crate::number::{ZAdd, ZMul};

    type Integers = (ZAdd, ZMul);
    type M2 = MatrixRing<Integers, 2>;

    fn matrix(rows: [[i32; 2]; 2]) -> SquareMatrix<Integers, 2> {
        SquareMatrix::from_rows(rows.map(|row| row.map(Z::from)))
    }

    fn samples() -> Vec<SquareMatrix<Integers, 2>> {
        [
            [[0, 0], [0, 0]],
            [[1, 0], [0, 1]],
            [[0, 1], [1, 0]],
            [[1, 2], [3, 4]],
            [[-2, 5], [0, 7]],
        ]
        .map(matrix)
        .to_vec()
    }

    #[test]
    fn square_matrices_satisfy_the_ring_laws() {
        for a in samples() {
            assert_eq!(M2::add(a.clone(), M2::zero()), a);
            assert_eq!(M2::multiply(a.clone(), M2::one()), a);
            assert_eq!(M2::multiply(M2::one(), a.clone()), a);
            assert_eq!(M2::add(a.clone(), M2::negate(a.clone())), M2::zero());
            for b in samples() {
                assert_eq!(M2::add(a.clone(), b.clone()), M2::add(b.clone(), a.clone()));
                for c in samples() {
                    assert_eq!(
                        M2::multiply(M2::multiply(a.clone(), b.clone()), c.clone()),
                        M2::multiply(a.clone(), M2::multiply(b.clone(), c.clone()))
                    );
                    assert_eq!(
                        M2::multiply(a.clone(), M2::add(b.clone(), c.clone())),
                        M2::add(
                            M2::multiply(a.clone(), b.clone()),
                            M2::multiply(a.clone(), c.clone())
                        )
                    );
                    assert_eq!(
                        M2::multiply(M2::add(a.clone(), b.clone()), c.clone()),
                        M2::add(
                            M2::multiply(a.clone(), c.clone()),
                            M2::multiply(b.clone(), c.clone())
                        )
                    );
                }
            }
        }
    }

    #[test]
    fn matrix_multiplication_does_not_commute() {
        let (a, b) = (matrix([[0, 1], [0, 0]]), matrix([[0, 0], [1, 0]]));
        assert_ne!(M2::multiply(a.clone(), b.clone()), M2::multiply(b, a));
    }

    #[test]
    fn scalars_act_centrally_through_scalar_matrices() {
        for a in samples() {
            let scaled = M2::scale(Z::from(3), a.clone());
            assert_eq!(
                M2::from_scalar(Z::from(3)),
                SquareMatrix::scalar(Z::from(3))
            );
            assert_eq!(M2::multiply(M2::from_scalar(Z::from(3)), a.clone()), scaled);
            assert_eq!(M2::multiply(a, M2::from_scalar(Z::from(3))), scaled);
        }
    }

    #[test]
    fn the_trace_is_linear_and_invariant_under_cyclic_permutation() {
        for a in samples() {
            for b in samples() {
                assert_eq!(M2::add(a.clone(), b.clone()).trace(), a.trace() + b.trace());
                assert_eq!(
                    M2::multiply(a.clone(), b.clone()).trace(),
                    M2::multiply(b.clone(), a.clone()).trace()
                );
            }
        }
    }

    #[test]
    fn the_determinant_is_multiplicative_and_alternating() {
        for a in samples() {
            for b in samples() {
                assert_eq!(
                    M2::multiply(a.clone(), b.clone()).determinant(),
                    Integers::multiply(a.determinant(), b.determinant())
                );
            }
        }
        assert_eq!(matrix([[1, 2], [3, 4]]).determinant(), Z::from(-2));
        assert_eq!(matrix([[0, 1], [1, 0]]).determinant(), Z::from(-1));
        assert_eq!(M2::one().determinant(), Z::from(1));
    }

    #[test]
    fn the_determinant_of_a_larger_matrix_is_the_signed_sum_over_permutations() {
        let a = SquareMatrix::<Integers, 3>::from_rows(
            [[2, -1, 0], [5, 3, 4], [-2, 7, 1]].map(|row| row.map(Z::from)),
        );
        // Expansion along the first row: 2 (3 - 28) + 1 (5 + 8).
        assert_eq!(a.determinant(), Z::from(-37));
        assert_eq!(a.transpose().determinant(), a.determinant());
    }

    #[test]
    fn the_inverse_is_a_two_sided_inverse_and_singular_matrices_have_none() {
        use crate::number::{Q, QAdd, QMul};

        type Rationals = (QAdd, QMul);
        let rational = |text: &str| text.parse::<Q>().unwrap();
        let a = SquareMatrix::<Rationals, 2>::from_rows([
            [rational("1"), rational("2")],
            [rational("3"), rational("4")],
        ]);
        let inverse = a.inverse().unwrap();

        assert_eq!(inverse.entry(0, 0).clone(), rational("-2"),);
        assert_eq!(inverse.clone() * a.clone(), SquareMatrix::identity());
        assert_eq!(a * inverse, SquareMatrix::identity());

        let singular = SquareMatrix::<Rationals, 2>::from_rows([
            [rational("1"), rational("2")],
            [rational("2"), rational("4")],
        ]);
        assert!(singular.inverse().is_none());
    }

    #[test]
    fn the_adjoint_reverses_products_and_conjugates() {
        use crate::ring::complex::Complex;

        let complex = |re: i32, im: i32| Complex::<Integers>::new(Z::from(re), Z::from(im));
        let a = SquareMatrix::<Complexes<Integers>, 2>::from_rows([
            [complex(1, 2), complex(0, 1)],
            [complex(3, 0), complex(-1, -1)],
        ]);
        let b = SquareMatrix::<Complexes<Integers>, 2>::from_rows([
            [complex(0, 1), complex(2, 0)],
            [complex(1, -1), complex(4, 3)],
        ]);

        assert_eq!(a.adjoint().entry(0, 1), &complex(3, 0));
        assert_eq!(a.adjoint().entry(1, 0), &complex(0, -1));
        assert_eq!(a.adjoint().adjoint(), a);
        assert_eq!((a.clone() * b.clone()).adjoint(), b.adjoint() * a.adjoint());
    }

    #[test]
    fn applying_a_product_applies_the_factors_in_turn() {
        let column = [Z::from(2), Z::from(-3)];
        for a in samples() {
            for b in samples() {
                assert_eq!(
                    M2::multiply(a.clone(), b.clone()).apply(&column),
                    a.apply(&b.apply(&column))
                );
            }
        }
    }

    #[test]
    fn square_matrices_are_written_by_rows_and_as_a_latex_matrix() {
        use crate::ring::complex::{Complex, Complexes};

        let a = matrix([[1, -2], [0, 4]]);
        assert_eq!(a.to_string(), "[[1, -2], [0, 4]]");
        assert_eq!(
            a.latex().to_string(),
            "\\begin{pmatrix} 1 & -2 \\\\ 0 & 4 \\end{pmatrix}"
        );

        let complex = |re: i32, im: i32| Complex::<Integers>::new(Z::from(re), Z::from(im));
        let b = SquareMatrix::<Complexes<Integers>, 2>::from_rows([
            [complex(0, -1), complex(2, 3)],
            [complex(1, 0), complex(0, 0)],
        ]);
        assert_eq!(b.to_string(), "[[-i, 2 + 3*i], [1, 0]]");
        assert_eq!(
            b.latex().to_string(),
            "\\begin{pmatrix} -i & 2 + 3 i \\\\ 1 & 0 \\end{pmatrix}"
        );
    }
}
