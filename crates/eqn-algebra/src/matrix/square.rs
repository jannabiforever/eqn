use std::fmt;
use std::marker::PhantomData;
use std::ops::{Add, Mul, Neg};

use eqn_core::op::BinaryOperator;
use eqn_core::print::{Math, ToMath};
use eqn_core::set::Set;

use crate::matrix::Matrix;
use crate::module::{Module, ModuleElem, ModuleScalar};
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
