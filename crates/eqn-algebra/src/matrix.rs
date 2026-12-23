use std::fmt;

use eqn_core::print::{Math, ToMath};
use eqn_parser::{Assoc, ToAst};

use crate::field::Field;
use crate::ring::domain::EuclideanDomain;
use crate::ring::{RingElem, SemiRing, SemiRingExpr};

/// The Hermite and Smith normal forms of a matrix over a Euclidean domain.
pub mod normal_form;
/// The ring `M_N(R)` of square matrices of one size.
pub mod square;

/// The matrices over a semiring, of every shape:
/// `\bigcup_{m, n} R^{m \times n}`. Sum and product are defined between
/// matrices whose shapes agree, and the elementary row operations are the
/// invertible ones over any ring.
///
/// # Mental model
///
/// A rectangle of entries, with row operations as the way to ask questions
/// of it: swapping rows, scaling a row, adding a multiple of one row to
/// another. What those operations can reach depends on what the entries
/// can do. Over a ring they never lose information; over a Euclidean
/// domain, such as the integers, the Euclidean algorithm on two entries
/// clears one of them, so a matrix can be brought to echelon form; over a
/// field every nonzero entry can be inverted, so the form is fully
/// reduced and the kernel can be read off.
///
/// # Why this shape
///
/// The shape is a run-time property, not part of the type, because the
/// operations that matter change it: augmenting a matrix by the identity,
/// splitting off a block. Operations between matrices of the wrong shape
/// panic and say so under `# Panics`. The size is in the type only for
/// [`square::SquareMatrix`], where it buys a ring: `N \times N` matrices
/// can be added and multiplied with no shape to check.
///
/// Each operation is available exactly where its entries support it: the
/// product needs a semiring, elimination needs a Euclidean domain and
/// the kernel needs a field. A question that only a field can answer,
/// asked of integer entries, does not compile, rather than quietly
/// computing something else.
///
/// # Examples
///
/// The product of integer matrices, which is associative and in general
/// not commutative:
///
/// ```
/// use eqn_algebra::matrix::Matrix;
/// use eqn_algebra::number::{ZAdd, ZMul};
/// use eqn_core::set::Z;
///
/// type M = Matrix<(ZAdd, ZMul)>;
///
/// let a = M::from_rows(vec![
///     vec![Z::from(1), Z::from(2)],
///     vec![Z::from(3), Z::from(4)],
/// ]);
/// let swap = M::from_rows(vec![
///     vec![Z::from(0), Z::from(1)],
///     vec![Z::from(1), Z::from(0)],
/// ]);
///
/// assert_eq!((&a * &a).to_string(), "[[7, 10], [15, 22]]");
/// assert_eq!((&a * &swap).to_string(), "[[2, 1], [4, 3]]");
/// assert_eq!((&swap * &a).to_string(), "[[3, 4], [1, 2]]");
/// ```
///
/// The kernel over a field. Over the integers modulo 5 the rows
/// `(1, 2, 3)` and `(2, 4, 1)` have two vectors left over:
///
/// ```
/// use eqn_algebra::field::{Fp, PrimeField};
/// use eqn_algebra::matrix::Matrix;
///
/// let a = Matrix::<PrimeField<5>>::from_rows(vec![
///     vec![Fp::new(1), Fp::new(2), Fp::new(3)],
///     vec![Fp::new(2), Fp::new(4), Fp::new(1)],
/// ]);
///
/// let kernel = a.kernel();
/// assert_eq!(kernel.len(), 2);
/// for v in &kernel {
///     assert!(a.rows().iter().all(|row| {
///         row.iter()
///             .zip(v)
///             .fold(Fp::<5>::new(0), |sum, (a, x)| sum + *a * *x)
///             == Fp::new(0)
///     }));
/// }
/// ```
///
/// and the integers, which are not a field, do not offer it:
///
/// ```compile_fail,E0599
/// use eqn_algebra::matrix::Matrix;
/// use eqn_algebra::number::{ZAdd, ZMul};
///
/// let a = Matrix::<(ZAdd, ZMul)>::identity(2);
/// let _ = a.kernel();
/// ```
///
/// # See also
///
/// [`normal_form`] for the Hermite and Smith forms,
/// [`square::MatrixRing`] for the ring of square matrices, and
/// [`crate::tropical`] for linear systems over semirings that have no
/// subtraction.
#[derive_where::derive_where(Clone, Debug, Eq, Hash, PartialEq; RingElem<R>)]
pub struct Matrix<R: SemiRing> {
    cols: usize,
    rows: Vec<Vec<RingElem<R>>>,
}

/// The rows in brackets, in brackets: `[[1, 2], [3, 4]]`, and `[]` for a
/// matrix without rows.
impl<R: SemiRing> fmt::Display for Matrix<R>
where
    RingElem<R>: fmt::Display,
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("[")?;
        for (i, row) in self.rows.iter().enumerate() {
            f.write_str(if i > 0 { ", [" } else { "[" })?;
            for (j, entry) in row.iter().enumerate() {
                if j > 0 {
                    f.write_str(", ")?;
                }
                entry.fmt(f)?;
            }
            f.write_str("]")?;
        }
        f.write_str("]")
    }
}

/// The matrix by its rows, for a [`Printer`](eqn_core::print::Printer):
/// in LaTeX, a `pmatrix`.
///
/// An entry is read as a ring expression where its text is one, so that
/// `3*x^2` is written as mathematics, and is kept as text otherwise.
impl<R: SemiRing> ToMath for Matrix<R>
where
    RingElem<R>: fmt::Display,
{
    fn to_math(&self) -> Math {
        Math::Matrix(
            self.rows
                .iter()
                .map(|row| row.iter().map(Self::entry_math).collect())
                .collect(),
        )
    }
}

impl<R: SemiRing> Matrix<R>
where
    RingElem<R>: fmt::Display,
{
    fn entry_math(entry: &RingElem<R>) -> Math {
        let text = entry.to_string();
        SemiRingExpr::<R>::notation()
            .and_then(|grammar| grammar.infix("-", 1, Assoc::Left))
            .and_then(|grammar| {
                let ast = grammar.parse(&text)?;
                Ok(Math::from_ast(&ast, &grammar))
            })
            .unwrap_or(Math::Number(text))
    }
}

impl<R: SemiRing> Matrix<R> {
    /// The matrix with the given rows.
    ///
    /// # Panics
    ///
    /// If the rows do not all have the same length.
    /// [`Self::checked_from_rows`] returns `None` instead.
    pub fn from_rows(rows: Vec<Vec<RingElem<R>>>) -> Self {
        Self::checked_from_rows(rows).expect("the rows of a matrix have one length")
    }

    /// The matrix with the given rows, or `None` if the rows do not all have
    /// the same length.
    pub fn checked_from_rows(rows: Vec<Vec<RingElem<R>>>) -> Option<Self> {
        let cols = rows.first().map_or(0, Vec::len);
        rows.iter()
            .all(|row| row.len() == cols)
            .then_some(Self { cols, rows })
    }

    /// The sum `self + other`, or `None` if the two matrices differ in shape.
    pub fn checked_add(self, other: Self) -> Option<Self> {
        (self.row_count() == other.row_count() && self.cols == other.cols).then(|| Self {
            cols: self.cols,
            rows: self
                .rows
                .into_iter()
                .zip(other.rows)
                .map(|(a, b)| a.into_iter().zip(b).map(|(a, b)| R::add(a, b)).collect())
                .collect(),
        })
    }

    /// The product `self \cdot other`, or `None` if `self` has a number of
    /// columns other than the number of rows of `other`.
    pub fn checked_mul(&self, other: &Self) -> Option<Self> {
        (self.cols == other.row_count()).then(|| Self {
            cols: other.cols,
            rows: self
                .rows
                .iter()
                .map(|row| {
                    (0..other.cols)
                        .map(|j| {
                            row.iter()
                                .zip(&other.rows)
                                .map(|(a, other_row)| R::multiply(a.clone(), other_row[j].clone()))
                                .fold(R::zero(), R::add)
                        })
                        .collect()
                })
                .collect(),
        })
    }

    /// The `rows \times cols` matrix whose entries are all zero.
    pub fn zero(rows: usize, cols: usize) -> Self {
        Self {
            cols,
            rows: vec![vec![R::zero(); cols]; rows],
        }
    }

    /// The `n \times n` identity matrix.
    pub fn identity(n: usize) -> Self {
        let mut identity = Self::zero(n, n);
        for (i, row) in identity.rows.iter_mut().enumerate() {
            row[i] = R::one();
        }
        identity
    }

    /// The number of rows.
    pub fn row_count(&self) -> usize {
        self.rows.len()
    }

    /// The number of columns.
    pub fn col_count(&self) -> usize {
        self.cols
    }

    /// The rows, top to bottom.
    pub fn rows(&self) -> &[Vec<RingElem<R>>] {
        &self.rows
    }

    /// The rows, top to bottom.
    pub fn into_rows(self) -> Vec<Vec<RingElem<R>>> {
        self.rows
    }

    /// The entry in row `i` and column `j`, counted from zero.
    ///
    /// # Panics
    ///
    /// If `(i, j)` is outside the matrix.
    pub fn entry(&self, i: usize, j: usize) -> &RingElem<R> {
        &self.rows[i][j]
    }

    /// The entry in row `i` and column `j`, counted from zero, mutably.
    ///
    /// # Panics
    ///
    /// If `(i, j)` is outside the matrix.
    pub fn entry_mut(&mut self, i: usize, j: usize) -> &mut RingElem<R> {
        &mut self.rows[i][j]
    }

    /// The transpose, whose `(i, j)` entry is the `(j, i)` entry.
    pub fn transpose(&self) -> Self {
        Self {
            cols: self.row_count(),
            rows: (0..self.cols)
                .map(|j| self.rows.iter().map(|row| row[j].clone()).collect())
                .collect(),
        }
    }

    /// The block matrix `(self | right)`.
    ///
    /// # Panics
    ///
    /// If the two matrices differ in their number of rows.
    /// [`Self::checked_augment`] returns `None` instead.
    pub fn augment(self, right: Self) -> Self {
        self.checked_augment(right)
            .expect("blocks side by side have the same number of rows")
    }

    /// The block matrix `(self | right)`, or `None` if the two matrices
    /// differ in their number of rows.
    pub fn checked_augment(self, right: Self) -> Option<Self> {
        (self.row_count() == right.row_count()).then(|| Self {
            cols: self.cols + right.cols,
            rows: self
                .rows
                .into_iter()
                .zip(right.rows)
                .map(|(mut left, right)| {
                    left.extend(right);
                    left
                })
                .collect(),
        })
    }

    /// Exchanges rows `i` and `j`.
    ///
    /// # Panics
    ///
    /// If either row is outside the matrix.
    pub fn swap_rows(&mut self, i: usize, j: usize) {
        self.rows.swap(i, j);
    }

    /// Multiplies row `i` by `scalar` on the left. It is invertible exactly
    /// when `scalar` is a unit.
    ///
    /// # Panics
    ///
    /// If the row is outside the matrix.
    pub fn scale_row(&mut self, i: usize, scalar: &RingElem<R>) {
        for entry in &mut self.rows[i] {
            *entry = R::multiply(scalar.clone(), entry.clone());
        }
    }

    /// Adds `scalar` times row `source` to row `target`.
    ///
    /// # Panics
    ///
    /// If either row is outside the matrix, or `source == target`.
    pub fn add_scaled_row(&mut self, target: usize, scalar: &RingElem<R>, source: usize) {
        assert_ne!(target, source, "a row is not added to itself");
        for j in 0..self.cols {
            let scaled = R::multiply(scalar.clone(), self.rows[source][j].clone());
            self.rows[target][j] = R::add(self.rows[target][j].clone(), scaled);
        }
    }
}

impl<R: EuclideanDomain> Matrix<R> {
    /// Brings the first `columns` columns to row echelon form by row
    /// operations that are invertible over `R`, and returns the pivot
    /// column of each of the leading rows. Below a pivot the column is
    /// zero, and each pivot is a gcd of the entries it replaced.
    ///
    /// # Panics
    ///
    /// If the matrix has fewer than `columns` columns.
    pub fn echelon_rows(&mut self, columns: usize) -> Vec<usize> {
        assert!(
            columns <= self.cols,
            "the columns to reduce are in the matrix"
        );
        let mut pivots = Vec::new();
        for column in 0..columns {
            let rank = pivots.len();
            if rank == self.row_count() {
                break;
            }
            for row in rank + 1..self.row_count() {
                // NOTE: the Euclidean algorithm on the two entries, carried
                // out on their rows.
                while self.rows[row][column] != R::zero() {
                    let (quotient, _) =
                        R::div_rem(self.rows[rank][column].clone(), &self.rows[row][column]);
                    self.add_scaled_row(rank, &R::negate(quotient), row);
                    self.swap_rows(rank, row);
                }
            }
            if self.rows[rank][column] != R::zero() {
                pivots.push(column);
            }
        }
        pivots
    }
}

impl<F: Field> Matrix<F> {
    /// Brings the matrix to reduced row echelon form and returns the pivot
    /// column of each of the leading rows: every pivot is one and the rest
    /// of its column is zero.
    pub fn reduce_rows(&mut self) -> Vec<usize> {
        let mut pivots = Vec::new();
        for column in 0..self.cols {
            let rank = pivots.len();
            let Some(row) =
                (rank..self.row_count()).find(|&row| self.rows[row][column] != F::zero())
            else {
                continue;
            };
            self.swap_rows(rank, row);
            self.scale_row(rank, &F::invert(self.rows[rank][column].clone()));
            for other in (0..self.row_count()).filter(|&other| other != rank) {
                let entry = self.rows[other][column].clone();
                if entry != F::zero() {
                    self.add_scaled_row(other, &F::negate(entry), rank);
                }
            }
            pivots.push(column);
        }
        pivots
    }

    /// A basis of the kernel `\{v : A v = 0\}`, one vector per column
    /// without a pivot: that coordinate is one, and the other coordinates
    /// without a pivot are zero.
    pub fn kernel(&self) -> Vec<Vec<RingElem<F>>> {
        let mut reduced = self.clone();
        let pivots = reduced.reduce_rows();
        (0..self.cols)
            .filter(|column| !pivots.contains(column))
            .map(|free| {
                let mut vector = vec![F::zero(); self.cols];
                vector[free] = F::one();
                for (row, &pivot) in pivots.iter().enumerate() {
                    vector[pivot] = F::negate(reduced.rows[row][free].clone());
                }
                vector
            })
            .collect()
    }
}

/// The entrywise sum.
///
/// # Panics
///
/// If the two matrices differ in shape. [`Matrix::checked_add`] returns
/// `None` instead.
impl<R: SemiRing> std::ops::Add for Matrix<R> {
    type Output = Self;

    fn add(self, other: Self) -> Self {
        self.checked_add(other)
            .expect("matrices that are added have the same shape")
    }
}

/// The matrix product `self \cdot other`.
///
/// # Panics
///
/// If `self` has a number of columns other than the number of rows of
/// `other`. [`Matrix::checked_mul`] returns `None` instead.
impl<R: SemiRing> std::ops::Mul for &Matrix<R> {
    type Output = Matrix<R>;

    fn mul(self, other: Self) -> Matrix<R> {
        self.checked_mul(other)
            .expect("a product needs as many columns on the left as rows on the right")
    }
}

#[cfg(test)]
mod tests {
    use eqn_core::set::Z;

    use super::*;
    use crate::number::{ZAdd, ZMul};

    type Integers = (ZAdd, ZMul);
    type M = Matrix<Integers>;

    #[test]
    fn a_matrix_prints_its_rows_in_brackets() {
        assert_eq!(matrix(&[[1, 2], [3, -4]]).to_string(), "[[1, 2], [3, -4]]");
        assert_eq!(matrix(&[[1, 2, 3]]).to_string(), "[[1, 2, 3]]");
        assert_eq!(M::zero(2, 0).to_string(), "[[], []]");
        assert_eq!(M::zero(0, 0).to_string(), "[]");
    }

    fn matrix<const C: usize>(rows: &[[i64; C]]) -> M {
        M::from_rows(
            rows.iter()
                .map(|row| row.iter().copied().map(Z::from).collect())
                .collect(),
        )
    }

    fn samples() -> [M; 4] {
        [
            matrix(&[[1, 2], [3, 4]]),
            matrix(&[[0, -1], [1, 0]]),
            matrix(&[[2, 0], [5, -3]]),
            M::identity(2),
        ]
    }

    #[test]
    fn matrix_product_is_associative_but_not_commutative() {
        for a in samples() {
            for b in samples() {
                for c in samples() {
                    assert_eq!(&(&a * &b) * &c, &a * &(&b * &c));
                }
            }
        }
        let [a, b, ..] = samples();
        assert_ne!(&a * &b, &b * &a);
    }

    #[test]
    fn identity_matrix_is_neutral_on_both_sides() {
        let a = matrix(&[[1, 2, 3], [4, 5, 6]]);
        assert_eq!(&M::identity(2) * &a, a);
        assert_eq!(&a * &M::identity(3), a);
    }

    #[test]
    fn product_distributes_over_sum() {
        for a in samples() {
            for b in samples() {
                for c in samples() {
                    assert_eq!(&a * &(b.clone() + c.clone()), &a * &b + &a * &c);
                }
            }
        }
    }

    #[test]
    fn transpose_reverses_products() {
        let a = matrix(&[[1, 2, 3], [4, 5, 6]]);
        let b = matrix(&[[1, 0], [2, -1], [0, 7]]);
        assert_eq!((&a * &b).transpose(), &b.transpose() * &a.transpose());
        assert_eq!(a.transpose().transpose(), a);
    }

    #[test]
    fn row_operations_are_left_multiplication_by_elementary_matrices() {
        let a = matrix(&[[1, 2], [3, 4], [5, 6]]);

        let mut swapped = a.clone();
        swapped.swap_rows(0, 2);
        let mut swap = M::identity(3);
        swap.swap_rows(0, 2);
        assert_eq!(swapped, &swap * &a);

        let mut sheared = a.clone();
        sheared.add_scaled_row(1, &Z::from(-3), 0);
        let mut shear = M::identity(3);
        shear.add_scaled_row(1, &Z::from(-3), 0);
        assert_eq!(sheared, &shear * &a);

        let mut scaled = a.clone();
        scaled.scale_row(2, &Z::from(7));
        let mut scale = M::identity(3);
        scale.scale_row(2, &Z::from(7));
        assert_eq!(scaled, &scale * &a);
    }

    #[test]
    fn a_shear_is_undone_by_the_opposite_shear() {
        let a = matrix(&[[1, 2], [3, 4]]);
        let mut b = a.clone();
        b.add_scaled_row(0, &Z::from(5), 1);
        b.add_scaled_row(0, &Z::from(-5), 1);
        assert_eq!(a, b);
    }

    #[test]
    fn augmenting_keeps_both_blocks() {
        let a = matrix(&[[1, 2], [3, 4]]);
        let b = matrix(&[[5], [6]]);
        assert_eq!(a.augment(b), matrix(&[[1, 2, 5], [3, 4, 6]]));
    }

    #[test]
    fn echelon_rows_keep_the_row_lattice_and_clear_below_each_pivot() {
        for rows in [
            vec![[4, 6, 1], [6, 9, 0], [10, 2, 5]],
            vec![[0, 0, 0], [2, 4, 6], [3, 6, 9]],
            vec![[6, 10, 15], [0, 0, 0], [0, 0, 0]],
        ] {
            let a = matrix(&rows);
            let mut reduced = a.clone().augment(M::identity(3));
            let pivots = reduced.echelon_rows(3);

            let (echelon, transform): (Vec<_>, Vec<_>) = reduced
                .into_rows()
                .into_iter()
                .map(|mut row| {
                    let transform = row.split_off(3);
                    (row, transform)
                })
                .unzip();
            let (echelon, transform) = (M::from_rows(echelon), M::from_rows(transform));

            assert_eq!(&transform * &a, echelon);
            for (rank, &pivot) in pivots.iter().enumerate() {
                assert_ne!(*echelon.entry(rank, pivot), Z::ZERO);
                for row in rank + 1..3 {
                    assert!(echelon.rows()[row][..=pivot].iter().all(|e| *e == Z::ZERO));
                }
            }
            for row in pivots.len()..3 {
                assert!(echelon.rows()[row].iter().all(|e| *e == Z::ZERO));
            }
        }
    }

    #[test]
    fn the_first_pivot_of_an_integer_column_is_its_gcd_up_to_sign() {
        let mut column = matrix(&[[12], [18], [30]]);
        column.echelon_rows(1);
        assert!([Z::from(6), Z::from(-6)].contains(column.entry(0, 0)));
    }

    #[test]
    fn the_kernel_is_annihilated_and_has_the_dimension_of_the_nullity() {
        use crate::number::{QAdd, QMul};

        type Rationals = (QAdd, QMul);
        let rational =
            |n: i64| crate::number::Q::new(crate::field::fraction::Fraction::integral(Z::from(n)));
        let a = Matrix::<Rationals>::from_rows(
            [[1, 2, 3, 4], [2, 4, 6, 8], [0, 1, 1, 0]]
                .map(|row| row.map(rational).to_vec())
                .to_vec(),
        );

        let kernel = a.kernel();
        assert_eq!(kernel.len(), 2);
        for vector in &kernel {
            let column = Matrix::from_rows(vector.iter().cloned().map(|v| vec![v]).collect());
            assert_eq!(&a * &column, Matrix::zero(3, 1));
        }
        assert_ne!(kernel[0], kernel[1]);
        assert_eq!(
            Matrix::<Rationals>::identity(3).kernel(),
            Vec::<Vec<_>>::new()
        );
    }

    #[test]
    fn checked_matrix_operations_reject_mismatched_shapes() {
        let a = matrix(&[[1, 2], [3, 4]]);
        let row = matrix(&[[1, 2]]);

        assert_eq!(
            M::checked_from_rows(vec![vec![], vec![]]).map(|m| m.col_count()),
            Some(0)
        );
        assert_eq!(a.clone().checked_add(row.clone()), None);
        assert_eq!(
            a.clone().checked_add(a.clone()),
            Some(a.clone() + a.clone())
        );
        assert_eq!(row.checked_mul(&row), None);
        assert_eq!(row.checked_mul(&a), Some(&row * &a));
        assert_eq!(a.clone().checked_augment(row), None);
        assert_eq!(
            a.clone().checked_augment(a.clone()),
            Some(a.clone().augment(a))
        );
    }
}
