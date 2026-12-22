use std::fmt;
use std::marker::PhantomData;

use eqn_core::quotient::NormalForm;
use eqn_core::set::Set;

use super::Matrix;
use crate::ring::domain::{EuclideanDomain, ResidueSystem};
use crate::ring::{RingElem, SemiRing};

impl<R: SemiRing> Set for Matrix<R> {}

impl<R: SemiRing> Matrix<R> {
    /// Exchanges columns `i` and `j`.
    fn swap_columns(&mut self, i: usize, j: usize) {
        for row in &mut self.rows {
            row.swap(i, j);
        }
    }

    /// Adds column `source` times `scalar` to column `target`.
    fn add_scaled_column(&mut self, target: usize, scalar: &RingElem<R>, source: usize) {
        for row in &mut self.rows {
            let scaled = R::multiply(row[source].clone(), scalar.clone());
            row[target] = R::add(row[target].clone(), scaled);
        }
    }

    /// The blocks `(L, R)` of `self = (L | R)`, where `L` has `columns`
    /// columns.
    fn split_columns(self, columns: usize) -> (Self, Self) {
        let right_cols = self.cols - columns;
        let (left, right) = self
            .rows
            .into_iter()
            .map(|mut row| {
                let right = row.split_off(columns);
                (row, right)
            })
            .unzip();
        (
            Self {
                cols: columns,
                rows: left,
            },
            Self {
                cols: right_cols,
                rows: right,
            },
        )
    }
}

// ================================================================================
// Hermite normal form
// ================================================================================

/// A Hermite decomposition `H = U A` of a matrix `A` over a Euclidean
/// domain with chosen residues: `U` is invertible and `H` is the Hermite
/// normal form of `A`.
///
/// `H` is in row echelon form: its nonzero rows come first, and the pivot
/// of each, its first nonzero entry, lies to the right of the pivot above
/// it. Each pivot is the chosen associate of its class, and every entry
/// above a pivot is the chosen residue of its class modulo that pivot.
///
/// `H` depends only on the module that the rows of `A` span.
#[derive_where::derive_where(Clone, Debug, Eq, PartialEq)]
pub struct HermiteDecomposition<R: ResidueSystem> {
    transform: Matrix<R>,
    form: Matrix<R>,
    pivots: Vec<usize>,
}

/// `H = [...], U = [...]`: the normal form, then the transform.
impl<R: ResidueSystem> fmt::Display for HermiteDecomposition<R>
where
    RingElem<R>: fmt::Display,
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "H = {}, U = {}", self.form, self.transform)
    }
}

impl<R: ResidueSystem> HermiteDecomposition<R> {
    /// The invertible matrix `U`.
    pub fn transform(&self) -> &Matrix<R> {
        &self.transform
    }

    /// The Hermite normal form `H`.
    pub fn form(&self) -> &Matrix<R> {
        &self.form
    }

    /// The Hermite normal form `H`.
    pub fn into_form(self) -> Matrix<R> {
        self.form
    }

    /// The column of the pivot of each nonzero row of `H`, top to bottom.
    pub fn pivots(&self) -> &[usize] {
        &self.pivots
    }

    /// The rank of `A`, the number of nonzero rows of `H`.
    pub fn rank(&self) -> usize {
        self.pivots.len()
    }
}

impl<R: ResidueSystem> Matrix<R> {
    /// The Hermite decomposition `H = U A` of this matrix `A`.
    pub fn hermite_decomposition(&self) -> HermiteDecomposition<R> {
        let mut reduced = self.clone().augment(Self::identity(self.row_count()));
        let pivots = reduced.echelon_rows(self.cols);
        for (rank, &pivot) in pivots.iter().enumerate() {
            let unit = R::normal_unit(&reduced.rows[rank][pivot]);
            reduced.scale_row(rank, &unit);
            // NOTE: the row of a pivot is zero to the left of it, so the
            // residues already chosen above the earlier pivots stay.
            for above in 0..rank {
                let (quotient, _) = R::div_residue(
                    reduced.rows[above][pivot].clone(),
                    &reduced.rows[rank][pivot],
                );
                reduced.add_scaled_row(above, &R::negate(quotient), rank);
            }
        }
        let (form, transform) = reduced.split_columns(self.cols);
        HermiteDecomposition {
            transform,
            form,
            pivots,
        }
    }
}

/// The Hermite normal form over a Euclidean domain with chosen residues.
/// Two matrices of one shape have the same Hermite normal form exactly
/// when one is `U` times the other for an invertible `U`, which is when
/// their rows span the same module.
///
/// # Mental model
///
/// A canonical basis for the module that the rows span: of all the ways to
/// write down the same lattice, the echelon one with reduced entries above
/// every pivot. Two bases of one lattice reduce to the same matrix, so
/// comparing lattices is comparing forms.
///
/// # Why this shape
///
/// It is a [`NormalForm`], so the lattice itself is a
/// [`Quotient`](eqn_core::quotient::Quotient) of matrices, with equality
/// that means "same rows span" and not "same rows". Nothing else in the
/// library needs to know that: a quotient is the one device for forgetting
/// a choice of representative, here as it is for residues of integers.
///
/// # Examples
///
/// Two bases of the lattice of even pairs `\{(2a, 2b)\}` are equal as
/// quotients, and a different lattice is not:
///
/// ```
/// use eqn_algebra::matrix::Matrix;
/// use eqn_algebra::matrix::normal_form::HermiteNormalForm;
/// use eqn_algebra::number::{ZAdd, ZMul};
/// use eqn_core::quotient::Quotient;
/// use eqn_core::set::Z;
///
/// type Integers = (ZAdd, ZMul);
/// type Lattice = Quotient<Matrix<Integers>, HermiteNormalForm<Integers>>;
///
/// fn basis(rows: [[i32; 2]; 2]) -> Lattice {
///     Lattice::new(Matrix::from_rows(
///         rows.iter()
///             .map(|row| row.iter().copied().map(Z::from).collect())
///             .collect(),
///     ))
/// }
///
/// assert_eq!(basis([[2, 0], [0, 2]]), basis([[2, 2], [0, 2]]));
/// assert_ne!(basis([[2, 0], [0, 2]]), basis([[2, 0], [0, 4]]));
/// ```
///
/// The decomposition keeps the change of basis, `H = U A`:
///
/// ```
/// use eqn_algebra::matrix::Matrix;
/// use eqn_algebra::number::{ZAdd, ZMul};
/// use eqn_core::set::Z;
///
/// let a = Matrix::<(ZAdd, ZMul)>::from_rows(
///     [[2, 3, 6], [5, 6, 1], [8, 3, 1]]
///         .map(|row| row.map(Z::from).to_vec())
///         .to_vec(),
/// );
/// let decomposition = a.hermite_decomposition();
///
/// assert_eq!(
///     decomposition.form().to_string(),
///     "[[1, 0, 50], [0, 3, 28], [0, 0, 61]]"
/// );
/// assert_eq!(decomposition.transform() * &a, *decomposition.form());
/// ```
///
/// # See also
///
/// [`SmithNormalForm`] for matrices up to a change of both bases,
/// [`Matrix`] for the elimination it is built on, and
/// [`ResidueSystem`] for the residues that a choice of form fixes.
pub struct HermiteNormalForm<R: ResidueSystem>(PhantomData<R>);

impl<R: ResidueSystem> NormalForm<Matrix<R>> for HermiteNormalForm<R> {
    fn reduce(matrix: Matrix<R>) -> Matrix<R> {
        matrix.hermite_decomposition().into_form()
    }
}

// ================================================================================
// Smith normal form
// ================================================================================

/// A Smith decomposition `D = U A V` of a matrix `A` over a Euclidean
/// domain: `U` and `V` are invertible and `D` is the Smith normal form of
/// `A`.
///
/// `D` is zero off its diagonal, and each diagonal entry is the chosen
/// associate of its class and divides the next, so the nonzero ones come
/// first. They are the invariant factors of `A`, and `A` and `P A Q` have
/// the same ones for invertible `P` and `Q`.
#[derive_where::derive_where(Clone, Debug, Eq, PartialEq)]
pub struct SmithDecomposition<R: EuclideanDomain> {
    left: Matrix<R>,
    form: Matrix<R>,
    right: Matrix<R>,
}

/// `D = [...], U = [...], V = [...]`: the normal form, then the two
/// transforms.
impl<R: EuclideanDomain> fmt::Display for SmithDecomposition<R>
where
    RingElem<R>: fmt::Display,
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "D = {}, U = {}, V = {}",
            self.form, self.left, self.right
        )
    }
}

impl<R: EuclideanDomain> SmithDecomposition<R> {
    /// The invertible matrix `U`.
    pub fn left(&self) -> &Matrix<R> {
        &self.left
    }

    /// The Smith normal form `D`.
    pub fn form(&self) -> &Matrix<R> {
        &self.form
    }

    /// The Smith normal form `D`.
    pub fn into_form(self) -> Matrix<R> {
        self.form
    }

    /// The invertible matrix `V`.
    pub fn right(&self) -> &Matrix<R> {
        &self.right
    }

    /// The invariant factors of `A`: the nonzero diagonal entries of `D`
    /// in order, each dividing the next.
    pub fn invariant_factors(&self) -> Vec<RingElem<R>> {
        (0..self.form.row_count().min(self.form.cols))
            .map(|corner| self.form.rows[corner][corner].clone())
            .take_while(|factor| *factor != R::zero())
            .collect()
    }

    /// The rank of `A`, the number of its invariant factors.
    pub fn rank(&self) -> usize {
        self.invariant_factors().len()
    }

    fn swap_rows(&mut self, i: usize, j: usize) {
        self.form.swap_rows(i, j);
        self.left.swap_rows(i, j);
    }

    fn add_scaled_row(&mut self, target: usize, scalar: &RingElem<R>, source: usize) {
        self.form.add_scaled_row(target, scalar, source);
        self.left.add_scaled_row(target, scalar, source);
    }

    fn swap_columns(&mut self, i: usize, j: usize) {
        self.form.swap_columns(i, j);
        self.right.swap_columns(i, j);
    }

    fn add_scaled_column(&mut self, target: usize, scalar: &RingElem<R>, source: usize) {
        self.form.add_scaled_column(target, scalar, source);
        self.right.add_scaled_column(target, scalar, source);
    }

    /// Whether `divisor`, which is nonzero, divides `a`.
    fn divides(divisor: &RingElem<R>, a: &RingElem<R>) -> bool {
        R::div_rem(a.clone(), divisor).1 == R::zero()
    }

    /// Moves a nonzero entry of least norm among those at or beyond
    /// `(corner, corner)` in both coordinates to `(corner, corner)`, and
    /// says whether there was one.
    fn bring_least_entry_to(&mut self, corner: usize) -> bool {
        let least = (corner..self.form.row_count())
            .flat_map(|row| (corner..self.form.cols).map(move |column| (row, column)))
            .filter(|&(row, column)| self.form.rows[row][column] != R::zero())
            .min_by_key(|&(row, column)| R::norm(&self.form.rows[row][column]));
        let Some((row, column)) = least else {
            return false;
        };
        self.swap_rows(corner, row);
        self.swap_columns(corner, column);
        true
    }

    /// Makes the nonzero entry at `(corner, corner)` the only nonzero
    /// entry of its row and of its column, and a divisor of every entry
    /// beyond it in both coordinates.
    fn isolate(&mut self, corner: usize) {
        let (rows, columns) = (self.form.row_count(), self.form.cols);
        // NOTE: a division either clears an entry and leaves the corner
        // and the entries cleared before it alone, or puts a remainder of
        // smaller norm in the corner, and a row joins the row of the
        // corner only to bring such a remainder about. So the steps come
        // to an end.
        loop {
            let below = (corner + 1..rows).find(|&row| self.form.rows[row][corner] != R::zero());
            let beside =
                (corner + 1..columns).find(|&column| self.form.rows[corner][column] != R::zero());
            if let Some(row) = below {
                let (quotient, remainder) = R::div_rem(
                    self.form.rows[row][corner].clone(),
                    &self.form.rows[corner][corner],
                );
                self.add_scaled_row(row, &R::negate(quotient), corner);
                if remainder != R::zero() {
                    self.swap_rows(corner, row);
                }
            } else if let Some(column) = beside {
                let (quotient, remainder) = R::div_rem(
                    self.form.rows[corner][column].clone(),
                    &self.form.rows[corner][corner],
                );
                self.add_scaled_column(column, &R::negate(quotient), corner);
                if remainder != R::zero() {
                    self.swap_columns(corner, column);
                }
            } else {
                let pivot = &self.form.rows[corner][corner];
                let indivisible = (corner + 1..rows).find(|&row| {
                    self.form.rows[row][corner + 1..]
                        .iter()
                        .any(|entry| !Self::divides(pivot, entry))
                });
                match indivisible {
                    Some(row) => self.add_scaled_row(corner, &R::one(), row),
                    None => break,
                }
            }
        }
    }
}

impl<R: EuclideanDomain> Matrix<R> {
    /// The Smith decomposition `D = U A V` of this matrix `A`.
    pub fn smith_decomposition(&self) -> SmithDecomposition<R> {
        let mut decomposition = SmithDecomposition {
            left: Self::identity(self.row_count()),
            form: self.clone(),
            right: Self::identity(self.cols),
        };
        for corner in 0..self.row_count().min(self.cols) {
            if !decomposition.bring_least_entry_to(corner) {
                break;
            }
            decomposition.isolate(corner);
            let unit = R::normal_unit(&decomposition.form.rows[corner][corner]);
            decomposition.form.scale_row(corner, &unit);
            decomposition.left.scale_row(corner, &unit);
        }
        decomposition
    }
}

/// The Smith normal form over a Euclidean domain. Two matrices of one
/// shape have the same Smith normal form exactly when one is `U` times the
/// other times `V` for invertible `U` and `V`.
///
/// # Mental model
///
/// The shape of a linear map once the bases are forgotten: a diagonal of
/// invariant factors, each dividing the next. Over a field the only
/// invariant is the rank, and the form is a block of ones; over the
/// integers the factors say what is left of the map, for instance the
/// torsion of the cokernel.
///
/// # Examples
///
/// The invariant factors, and a quotient by them, which equates matrices
/// that differ by invertible changes of basis on both sides:
///
/// ```
/// use eqn_algebra::matrix::Matrix;
/// use eqn_algebra::matrix::normal_form::SmithNormalForm;
/// use eqn_algebra::number::{ZAdd, ZMul};
/// use eqn_core::quotient::Quotient;
/// use eqn_core::set::Z;
///
/// type Integers = (ZAdd, ZMul);
/// type Class = Quotient<Matrix<Integers>, SmithNormalForm<Integers>>;
///
/// fn matrix(rows: [[i32; 3]; 3]) -> Matrix<Integers> {
///     Matrix::from_rows(rows.map(|row| row.map(Z::from).to_vec()).to_vec())
/// }
///
/// let a = matrix([[2, 4, 4], [-6, 6, 12], [10, 4, 16]]);
/// assert_eq!(
///     a.smith_decomposition().invariant_factors(),
///     [2, 2, 156].map(Z::from)
/// );
///
/// let scrambled = matrix([[1, 1, 0], [0, 1, 0], [0, 0, 1]]);
/// assert_eq!(Class::new(&scrambled * &a), Class::new(a));
/// ```
///
/// # See also
///
/// [`HermiteNormalForm`] for the row-equivalence version.
pub struct SmithNormalForm<R: EuclideanDomain>(PhantomData<R>);

impl<R: EuclideanDomain> NormalForm<Matrix<R>> for SmithNormalForm<R> {
    fn reduce(matrix: Matrix<R>) -> Matrix<R> {
        matrix.smith_decomposition().into_form()
    }
}

#[cfg(test)]
mod tests {
    use eqn_core::quotient::Quotient;
    use eqn_core::set::Z;
    use num_integer::Integer;

    use super::*;
    use crate::field::{Fp, PrimeField};
    use crate::number::{ZAdd, ZMul};

    type Integers = (ZAdd, ZMul);
    type M = Matrix<Integers>;
    type F5 = PrimeField<5>;

    fn matrix<const C: usize>(rows: &[[i64; C]]) -> M {
        M::from_rows(
            rows.iter()
                .map(|row| row.iter().copied().map(Z::from).collect())
                .collect(),
        )
    }

    /// Matrices of several shapes and ranks, some without rows or columns.
    fn samples() -> Vec<M> {
        vec![
            matrix(&[[2, 4, 4], [-6, 6, 12], [10, 4, 16]]),
            matrix(&[[1, 2, 3], [4, 5, 6], [7, 8, 9]]),
            matrix(&[[0, 4, 6], [0, 6, 9], [0, 10, 2]]),
            matrix(&[[6, 10, 15], [0, 0, 0], [12, 20, 30]]),
            matrix(&[[2, 3, 6, 2], [5, 6, 1, 6], [8, 3, 1, 1]]),
            matrix(&[[3, 3, 1, 4], [0, 1, 0, 0], [0, 0, 19, 16], [0, 0, 0, 3]]),
            matrix(&[[6, 4], [10, 15], [0, 0], [4, 6]]),
            matrix(&[[12, -18, 30]]),
            matrix(&[[-7]]),
            M::zero(2, 3),
            M::zero(0, 3),
            M::zero(2, 0),
        ]
    }

    /// Every `2 \times 2` integer matrix with entries of absolute value at
    /// most `bound`.
    fn small_squares(bound: i64) -> Vec<M> {
        let entries = || -bound..=bound;
        entries()
            .flat_map(|a| entries().map(move |b| [a, b]))
            .flat_map(|top| entries().flat_map(move |c| entries().map(move |d| [top, [c, d]])))
            .map(|rows| matrix(&rows))
            .collect()
    }

    /// Invertible integer matrices of size `n`: products of elementary
    /// matrices.
    fn invertibles(n: usize) -> Vec<M> {
        let mut shear = M::identity(n);
        let mut cycle = M::identity(n);
        for row in 1..n {
            shear.add_scaled_row(row - 1, &Z::from(2 * row as i64 - 3), row);
            shear.add_scaled_row(row, &Z::from(row as i64 + 1), 0);
            cycle.swap_rows(row - 1, row);
        }
        if n > 0 {
            cycle.scale_row(0, &Z::from(-1));
        }
        vec![&shear * &cycle, &cycle * &shear, shear, cycle]
    }

    /// The determinant, by expansion along the first row.
    fn determinant(matrix: &M) -> Z {
        let Some(first) = matrix.rows().first() else {
            return Z::from(1);
        };
        first
            .iter()
            .enumerate()
            .map(|(column, entry)| {
                let minor = M::from_rows(
                    matrix.rows()[1..]
                        .iter()
                        .map(|row| {
                            let mut row = row.clone();
                            row.remove(column);
                            row
                        })
                        .collect(),
                );
                let sign = if column % 2 == 0 { 1 } else { -1 };
                Z::from(sign) * entry * determinant(&minor)
            })
            .sum()
    }

    /// The gcd of the `k \times k` minors of a matrix.
    fn minor_gcd(matrix: &M, k: usize) -> Z {
        let choices = |n: usize| {
            (0u32..1 << n)
                .filter(move |mask| mask.count_ones() as usize == k)
                .map(move |mask| (0..n).filter(move |i| mask >> i & 1 == 1))
        };
        choices(matrix.row_count())
            .flat_map(|rows| {
                choices(matrix.col_count()).map(move |columns| (rows.clone(), columns))
            })
            .map(|(rows, columns)| {
                let columns: Vec<_> = columns.collect();
                let rows = rows
                    .map(|i| {
                        columns
                            .iter()
                            .map(|&j| matrix.entry(i, j).clone())
                            .collect()
                    })
                    .collect();
                determinant(&M::from_rows(rows))
            })
            .fold(Z::ZERO, |gcd, minor| gcd.gcd(&minor))
    }

    fn is_invertible(matrix: &M) -> bool {
        [Z::from(1), Z::from(-1)].contains(&determinant(matrix))
    }

    /// Checks `H = U A` with `U` invertible and `H` in Hermite normal form.
    fn assert_hermite_decomposition(a: &M) {
        let decomposition = a.hermite_decomposition();
        let (transform, form) = (decomposition.transform(), decomposition.form());
        assert_eq!(&(transform * a), form);
        assert!(is_invertible(transform));

        let pivots = decomposition.pivots();
        assert!(pivots.windows(2).all(|pair| pair[0] < pair[1]));
        for (rank, &pivot) in pivots.iter().enumerate() {
            let entry = form.entry(rank, pivot);
            assert!(*entry > Z::ZERO);
            assert!(form.rows()[rank][..pivot].iter().all(|e| *e == Z::ZERO));
            for above in 0..rank {
                let residue = form.entry(above, pivot);
                assert!(Z::ZERO <= *residue && residue < entry);
            }
        }
        for row in &form.rows()[decomposition.rank()..] {
            assert!(row.iter().all(|e| *e == Z::ZERO));
        }
    }

    /// Checks `D = U A V` with `U` and `V` invertible and `D` in Smith
    /// normal form.
    fn assert_smith_decomposition(a: &M) {
        let decomposition = a.smith_decomposition();
        let (left, form, right) = (
            decomposition.left(),
            decomposition.form(),
            decomposition.right(),
        );
        assert_eq!(&(&(left * a) * right), form);
        assert!(is_invertible(left) && is_invertible(right));

        for (i, row) in form.rows().iter().enumerate() {
            for (j, entry) in row.iter().enumerate() {
                assert!(i == j || *entry == Z::ZERO);
            }
        }
        let diagonal: Vec<_> = (0..a.row_count().min(a.col_count()))
            .map(|corner| form.entry(corner, corner).clone())
            .collect();
        assert!(diagonal.iter().all(|d| *d >= Z::ZERO));
        assert!(
            diagonal
                .windows(2)
                .all(|pair| pair[1].is_multiple_of(&pair[0]))
        );
        assert_eq!(
            diagonal[..decomposition.rank()],
            decomposition.invariant_factors()
        );
        assert!(
            diagonal[decomposition.rank()..]
                .iter()
                .all(|d| *d == Z::ZERO)
        );
    }

    #[test]
    fn the_decompositions_of_the_unit_matrix_print_their_three_factors() {
        let one = matrix(&[[1]]);
        assert_eq!(
            one.hermite_decomposition().to_string(),
            "H = [[1]], U = [[1]]"
        );
        assert_eq!(
            one.smith_decomposition().to_string(),
            "D = [[1]], U = [[1]], V = [[1]]"
        );
    }

    #[test]
    fn a_hermite_decomposition_is_an_invertible_row_transform_onto_the_normal_form() {
        for a in samples().iter().chain(&small_squares(3)) {
            assert_hermite_decomposition(a);
        }
    }

    #[test]
    fn the_hermite_normal_form_of_an_integer_matrix_reduces_above_each_pivot() {
        assert_eq!(
            HermiteNormalForm::reduce(matrix(&[
                [3, 3, 1, 4],
                [0, 1, 0, 0],
                [0, 0, 19, 16],
                [0, 0, 0, 3]
            ])),
            matrix(&[[3, 0, 1, 1], [0, 1, 0, 0], [0, 0, 19, 1], [0, 0, 0, 3]])
        );
        assert_eq!(
            HermiteNormalForm::reduce(matrix(&[[2, 3, 6, 2], [5, 6, 1, 6], [8, 3, 1, 1]])),
            matrix(&[[1, 0, 50, -11], [0, 3, 28, -2], [0, 0, 61, -13]])
        );
        assert_eq!(
            HermiteNormalForm::reduce(matrix(&[[6, 4], [10, 15], [4, 6]])),
            matrix(&[[2, 3], [0, 5], [0, 0]])
        );
    }

    #[test]
    fn the_hermite_normal_form_does_not_depend_on_the_basis_of_the_row_lattice() {
        type Lattice = Quotient<M, HermiteNormalForm<Integers>>;

        for a in samples() {
            let lattice = Lattice::new(a.clone());
            assert_eq!(Lattice::new(lattice.representative().clone()), lattice);
            for basis_change in invertibles(a.row_count()) {
                assert_eq!(Lattice::new(&basis_change * &a), lattice);
            }
        }
        assert_ne!(
            Lattice::new(matrix(&[[1, 0], [0, 2]])),
            Lattice::new(matrix(&[[2, 0], [0, 1]]))
        );
    }

    #[test]
    fn a_smith_decomposition_is_diagonal_with_each_invariant_factor_dividing_the_next() {
        for a in samples().iter().chain(&small_squares(3)) {
            assert_smith_decomposition(a);
        }
    }

    #[test]
    fn the_first_invariant_factors_multiply_to_the_gcd_of_the_minors() {
        for a in samples().iter().chain(&small_squares(3)) {
            let factors = a.smith_decomposition().invariant_factors();
            for k in 1..=a.row_count().min(a.col_count()) {
                let product: Z = factors.iter().take(k).product();
                let expected = if k <= factors.len() { product } else { Z::ZERO };
                assert_eq!(minor_gcd(a, k), expected);
            }
        }
    }

    #[test]
    fn the_invariant_factors_of_an_integer_matrix_are_nonnegative_and_ascending() {
        let factors = |rows| matrix(rows).smith_decomposition().invariant_factors();
        assert_eq!(
            factors(&[[2, 4, 4], [-6, 6, 12], [10, 4, 16]]),
            [2, 2, 156].map(Z::from)
        );
        assert_eq!(
            factors(&[[6, 0, 0], [0, 10, 0], [0, 0, 15]]),
            [1, 30, 30].map(Z::from)
        );
        assert_eq!(
            factors(&[[1, 2, 3], [4, 5, 6], [7, 8, 9]]),
            [1, 3].map(Z::from)
        );
    }

    #[test]
    fn the_smith_normal_form_survives_invertible_changes_of_both_bases() {
        type Class = Quotient<M, SmithNormalForm<Integers>>;

        for a in samples() {
            let class = Class::new(a.clone());
            assert_eq!(Class::new(class.representative().clone()), class);
            for left in invertibles(a.row_count()) {
                for right in invertibles(a.col_count()) {
                    assert_eq!(Class::new(&(&left * &a) * &right), class);
                }
            }
        }
        assert_eq!(
            Class::new(matrix(&[[1, 0], [0, 2]])),
            Class::new(matrix(&[[2, 0], [0, 1]]))
        );
        assert_ne!(
            Class::new(matrix(&[[1, 0], [0, 4]])),
            Class::new(matrix(&[[2, 0], [0, 2]]))
        );
    }

    #[test]
    fn over_a_field_the_normal_forms_are_the_reduced_echelon_form_and_the_rank() {
        let residues = || (0..5).map(Fp::<5>::new);
        for a in residues() {
            for b in residues() {
                for c in residues() {
                    for d in residues() {
                        let matrix = Matrix::<F5>::from_rows(vec![vec![a, b], vec![c, d]]);
                        let mut reduced = matrix.clone();
                        let rank = reduced.reduce_rows().len();
                        assert_eq!(HermiteNormalForm::reduce(matrix.clone()), reduced);

                        let mut identity_block = Matrix::<F5>::zero(2, 2);
                        for corner in 0..rank {
                            *identity_block.entry_mut(corner, corner) = Fp::new(1);
                        }
                        assert_eq!(SmithNormalForm::reduce(matrix), identity_block);
                    }
                }
            }
        }
    }
}
