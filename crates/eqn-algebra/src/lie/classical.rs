use std::marker::PhantomData;
use std::ops::{Add, Mul, Neg};

use eqn_core::op::BinaryOperator;
use eqn_core::set::Set;

use super::LieAlgebra;
use super::structure::StructureConstants;
use crate::field::Field;
use crate::matrix::square::SquareMatrix;
use crate::module::{Module, ModuleElem, ModuleScalar};
use crate::ring::complex::{Complex, Complexes};
use crate::ring::{CommutativeRing, RingElem, SemiRing};

// ================================================================================
// Groups
// ================================================================================

/// The defining condition of a classical matrix group: the matrices `M` over
/// a commutative ring with `M^* M = 1`, and with `\det M = 1` for a special
/// group, where `M^*` is the transpose or the conjugate transpose.
///
/// # Mental model
///
/// The orthogonal and unitary groups are the same group over two rings: the
/// matrices that preserve the standard bilinear form on `R^N`, or the
/// standard Hermitian form on `R[i]^N`. A kind says which, and whether the
/// determinant is pinned to one.
///
/// # Why this shape
///
/// A group is named by its equation, so a kind carries the equation and
/// nothing else, and [`MatrixGroup`] is every group at once. The Lie algebra
/// of the group, the matrices that satisfy the equation to first order,
/// is part of the kind, so the passage from an algebra to its group is a
/// bound and not a lookup.
///
/// # See also
///
/// [`MatrixGroup`], [`AlgebraForm`] for the Lie algebras.
pub trait GroupForm {
    /// The ring of the entries.
    type Entries: CommutativeRing;
    /// The kind of the Lie algebra of the group.
    type Algebra: AlgebraForm<Entries = Self::Entries>;

    /// Whether the determinant is required to be one.
    const SPECIAL: bool;

    /// The adjoint `M^*` of a matrix.
    fn adjoint<const N: usize>(
        matrix: &SquareMatrix<Self::Entries, N>,
    ) -> SquareMatrix<Self::Entries, N>;

    /// Whether `M^* M = 1`, and `\det M = 1` for a special group.
    fn contains<const N: usize>(matrix: &SquareMatrix<Self::Entries, N>) -> bool {
        Self::adjoint(matrix) * matrix.clone() == SquareMatrix::identity()
            && (!Self::SPECIAL || matrix.determinant() == <Self::Entries>::one())
    }
}

/// The orthogonal group `O(N)` over the commutative ring `R`: the matrices
/// with `M^T M = 1`.
pub struct Orthogonal<R: CommutativeRing>(PhantomData<R>);

/// The special orthogonal group `SO(N)` over the commutative ring `R`: the
/// matrices with `M^T M = 1` and `\det M = 1`.
pub struct SpecialOrthogonal<R: CommutativeRing>(PhantomData<R>);

/// The unitary group `U(N)` over `R[i]`: the matrices with `M^\dagger M = 1`.
pub struct Unitary<R: CommutativeRing>(PhantomData<R>);

/// The special unitary group `SU(N)` over `R[i]`: the matrices with
/// `M^\dagger M = 1` and `\det M = 1`.
pub struct SpecialUnitary<R: CommutativeRing>(PhantomData<R>);

impl<R: CommutativeRing> GroupForm for Orthogonal<R> {
    type Entries = R;
    type Algebra = SkewSymmetric<R>;
    const SPECIAL: bool = false;

    fn adjoint<const N: usize>(matrix: &SquareMatrix<R, N>) -> SquareMatrix<R, N> {
        matrix.transpose()
    }
}

impl<R: CommutativeRing> GroupForm for SpecialOrthogonal<R> {
    type Entries = R;
    type Algebra = SkewSymmetric<R>;
    const SPECIAL: bool = true;

    fn adjoint<const N: usize>(matrix: &SquareMatrix<R, N>) -> SquareMatrix<R, N> {
        matrix.transpose()
    }
}

impl<R: CommutativeRing> GroupForm for Unitary<R> {
    type Entries = Complexes<R>;
    type Algebra = SkewHermitian<R>;
    const SPECIAL: bool = false;

    fn adjoint<const N: usize>(
        matrix: &SquareMatrix<Complexes<R>, N>,
    ) -> SquareMatrix<Complexes<R>, N> {
        matrix.adjoint()
    }
}

impl<R: CommutativeRing> GroupForm for SpecialUnitary<R> {
    type Entries = Complexes<R>;
    type Algebra = TracelessSkewHermitian<R>;
    const SPECIAL: bool = true;

    fn adjoint<const N: usize>(
        matrix: &SquareMatrix<Complexes<R>, N>,
    ) -> SquareMatrix<Complexes<R>, N> {
        matrix.adjoint()
    }
}

/// An element of the classical group of the kind `K`, an `N \times N` matrix
/// that satisfies the equation of the group.
///
/// # Mental model
///
/// A matrix with a certificate: the only way to hold one is to have
/// checked `M^* M = 1`, and `\det M = 1` where the group asks for it. The
/// product and the inverse then never check anything, because the group
/// is closed under both.
///
/// # Why this shape
///
/// A set carved out of the matrices by an equation is a type of its own,
/// whose constructor is the proof that the equation holds (Rule 008). The
/// product is then total on the type, and the structure that
/// [`Group`](crate::group::Group) infers from [`MatrixGroupMul`] is the
/// group and not a monoid of matrices that happens to contain inverses.
///
/// # Examples
///
/// `SU(2)` over the Gaussian rationals contains the rotation `\begin{pmatrix}
/// 3/5 & 4i/5 \\ 4i/5 & 3/5 \end{pmatrix}`, and its inverse is its
/// conjugate transpose:
///
/// ```
/// use eqn_algebra::group::Group;
/// use eqn_algebra::lie::classical::{MatrixGroup, SU};
/// use eqn_algebra::matrix::square::SquareMatrix;
/// use eqn_algebra::monoid::Monoid;
/// use eqn_algebra::number::{Q, QAdd, QMul};
/// use eqn_algebra::ring::complex::Complex;
///
/// type Rationals = (QAdd, QMul);
/// type Su2 = SU<Rationals, 2>;
///
/// let q = |text: &str| text.parse::<Q>().unwrap();
/// let real = |text: &str| Complex::<Rationals>::new(q(text), q("0"));
/// let imaginary = |text: &str| Complex::<Rationals>::new(q("0"), q(text));
///
/// let u = MatrixGroup::new(SquareMatrix::from_rows([
///     [real("3/5"), imaginary("4/5")],
///     [imaginary("4/5"), real("3/5")],
/// ]))
/// .unwrap();
///
/// assert_eq!(Su2::apply(u.clone(), Su2::inverse(u)), Su2::identity());
/// ```
///
/// A matrix that is orthogonal but has determinant `-1` is in `O(2)` and not
/// in `SO(2)`:
///
/// ```
/// use eqn_algebra::lie::classical::{MatrixGroup, Orthogonal, SpecialOrthogonal};
/// use eqn_algebra::matrix::square::SquareMatrix;
/// use eqn_algebra::number::{ZAdd, ZMul};
/// use eqn_core::set::Z;
///
/// type Integers = (ZAdd, ZMul);
///
/// let reflection = || {
///     SquareMatrix::<Integers, 2>::from_rows([[Z::from(0), Z::from(1)], [Z::from(1), Z::from(0)]])
/// };
///
/// assert!(MatrixGroup::<Orthogonal<Integers>, 2>::new(reflection()).is_some());
/// assert!(MatrixGroup::<SpecialOrthogonal<Integers>, 2>::new(reflection()).is_none());
/// ```
///
/// # See also
///
/// [`LieMatrices`] for the Lie algebra, and [`MatrixGroup::cayley`] for the
/// exact passage from the algebra to the group.
#[derive_where::derive_where(Clone, Debug, Eq, PartialEq; SquareMatrix<K::Entries, N>)]
pub struct MatrixGroup<K: GroupForm, const N: usize>(SquareMatrix<K::Entries, N>);

impl<K: GroupForm, const N: usize> MatrixGroup<K, N> {
    /// The matrix as an element of the group, or `None` when it does not
    /// satisfy the equation of the group.
    pub fn new(matrix: SquareMatrix<K::Entries, N>) -> Option<Self> {
        K::contains(&matrix).then_some(Self(matrix))
    }

    /// The identity matrix.
    pub fn identity() -> Self {
        Self(SquareMatrix::identity())
    }

    /// The element as a matrix.
    pub fn as_matrix(&self) -> &SquareMatrix<K::Entries, N> {
        &self.0
    }

    /// The element as a matrix, by value.
    pub fn into_matrix(self) -> SquareMatrix<K::Entries, N> {
        self.0
    }

    /// The matrix product, which stays in the group.
    pub fn compose(self, other: Self) -> Self {
        Self(self.0 * other.0)
    }

    /// The inverse, which is the adjoint matrix.
    pub fn inverse(self) -> Self {
        Self(K::adjoint(&self.0))
    }
}

impl<K: GroupForm, const N: usize> MatrixGroup<K, N>
where
    K::Entries: Field,
{
    /// The Cayley transform `(1 - X)(1 + X)^{-1}` of an element `X` of the
    /// Lie algebra, or `None` when `1 + X` is singular or the result is not in
    /// the group.
    ///
    /// Over a field in which `2` is invertible, it maps the skew-symmetric
    /// matrices into `SO(N)` by rational functions, so a rotation with
    /// rational entries comes from every skew-symmetric matrix with
    /// rational entries, and `\cos^2 + \sin^2 = 1` holds identically.
    pub fn cayley(x: &LieMatrices<K::Algebra, N>) -> Option<Self> {
        let identity = SquareMatrix::<K::Entries, N>::identity();
        let numerator = identity.clone() + (-x.0.clone());
        let denominator = (identity + x.0.clone()).inverse()?;
        Self::new(numerator * denominator)
    }
}

impl<K: GroupForm, const N: usize> Set for MatrixGroup<K, N> {}

/// Multiplication of the classical group `K`, the matrix product.
#[derive(BinaryOperator)]
#[operator(
    domain = MatrixGroup<K, N>,
    symbol = "*",
    apply = MatrixGroup::compose,
    identity = MatrixGroup::identity(),
    inverse = MatrixGroup::inverse,
    inverse_symbol = "/",
    associative
)]
pub struct MatrixGroupMul<K: GroupForm, const N: usize>(PhantomData<K>);

/// The orthogonal group `O(N)` over `R`, as a group.
pub type O<R, const N: usize> = (MatrixGroupMul<Orthogonal<R>, N>,);

/// The special orthogonal group `SO(N)` over `R`, as a group.
pub type SO<R, const N: usize> = (MatrixGroupMul<SpecialOrthogonal<R>, N>,);

/// The unitary group `U(N)` over `R[i]`, as a group.
pub type U<R, const N: usize> = (MatrixGroupMul<Unitary<R>, N>,);

/// The special unitary group `SU(N)` over `R[i]`, as a group.
pub type SU<R, const N: usize> = (MatrixGroupMul<SpecialUnitary<R>, N>,);

// ================================================================================
// Lie algebras
// ================================================================================

/// The defining condition and a basis of a classical Lie algebra of matrices
/// over the commutative ring `R`, which is the ring of its scalars.
///
/// The entries of the matrices are in `R` or in `R[i]`; the algebra is a
/// module over `R` either way, so the scalars of a unitary algebra are
/// real.
///
/// # Mental model
///
/// The algebra of a group is the tangent space at the identity, and for a
/// classical group that is the matrices `X` with `X + X^* = 0`, and
/// `\operatorname{tr} X = 0` where the determinant is fixed. A basis turns
/// each element into a list of scalars, and the lists are what make the
/// algebra a finite table.
///
/// # Why this shape
///
/// The bases are chosen so that the coordinates of a matrix are entries
/// of it or sums of entries, with no division. Then every algebra here
/// is a free module over `R` of the rank that the group has, not only over
/// a field, and the structure constants are integers.
///
/// # Hypotheses
///
/// The defining equations force the real part of a diagonal entry, and the
/// diagonal of a skew-symmetric matrix, to be killed by `2`. The bases span
/// the algebra when `2` is not a zero divisor in `R`; over a ring where it
/// is, such as the integers modulo four, there are elements that the
/// coordinates do not see.
///
/// # See also
///
/// [`LieMatrices`], [`MatrixLieAlgebra`] and [`GroupForm`].
pub trait AlgebraForm {
    /// The ring of scalars.
    type Scalars: CommutativeRing;
    /// The ring of the entries.
    type Entries: CommutativeRing;

    /// The rank of the algebra of `N \times N` matrices over its scalars.
    fn dimension(n: usize) -> usize;

    /// Whether the matrix satisfies the defining equation of the algebra.
    fn contains<const N: usize>(matrix: &SquareMatrix<Self::Entries, N>) -> bool;

    /// The scalar multiple of a matrix, entry by entry.
    fn scale<const N: usize>(
        scalar: &RingElem<Self::Scalars>,
        matrix: &SquareMatrix<Self::Entries, N>,
    ) -> SquareMatrix<Self::Entries, N>;

    /// The basis, one matrix for each coordinate.
    fn basis<const N: usize>() -> Vec<SquareMatrix<Self::Entries, N>>;

    /// The coordinates of a matrix of the algebra in the basis.
    fn coordinates<const N: usize>(
        matrix: &SquareMatrix<Self::Entries, N>,
    ) -> Vec<RingElem<Self::Scalars>>;
}

/// The algebra `\mathfrak{so}(N)` over `R`: the matrices with `X^T = -X`.
pub struct SkewSymmetric<R: CommutativeRing>(PhantomData<R>);

/// The algebra `\mathfrak{u}(N)` over `R`: the matrices over `R[i]` with
/// `X^\dagger = -X`.
pub struct SkewHermitian<R: CommutativeRing>(PhantomData<R>);

/// The algebra `\mathfrak{su}(N)` over `R`: the matrices over `R[i]` with
/// `X^\dagger = -X` and `\operatorname{tr} X = 0`.
pub struct TracelessSkewHermitian<R: CommutativeRing>(PhantomData<R>);

impl<R: CommutativeRing> AlgebraForm for SkewSymmetric<R> {
    type Scalars = R;
    type Entries = R;

    fn dimension(n: usize) -> usize {
        n * n.saturating_sub(1) / 2
    }

    fn contains<const N: usize>(matrix: &SquareMatrix<R, N>) -> bool {
        matrix.transpose() == -matrix.clone()
    }

    fn scale<const N: usize>(
        scalar: &RingElem<R>,
        matrix: &SquareMatrix<R, N>,
    ) -> SquareMatrix<R, N> {
        matrix.map(|entry| R::multiply(scalar.clone(), entry.clone()))
    }

    /// The matrices `E_{ij} - E_{ji}` for `i < j`, in lexicographic order.
    fn basis<const N: usize>() -> Vec<SquareMatrix<R, N>> {
        let mut basis = Vec::new();
        for i in 0..N {
            for j in i + 1..N {
                basis.push(SquareMatrix::from_fn(|r, c| {
                    if (r, c) == (i, j) {
                        R::one()
                    } else if (r, c) == (j, i) {
                        R::negate(R::one())
                    } else {
                        R::zero()
                    }
                }));
            }
        }
        basis
    }

    fn coordinates<const N: usize>(matrix: &SquareMatrix<R, N>) -> Vec<RingElem<R>> {
        let mut coordinates = Vec::new();
        for i in 0..N {
            for j in i + 1..N {
                coordinates.push(matrix.entry(i, j).clone());
            }
        }
        coordinates
    }
}

impl<R: CommutativeRing> SkewHermitian<R> {
    /// The matrices `E_{ij} - E_{ji}` and `i (E_{ij} + E_{ji})` for `i < j`.
    fn offdiagonal_basis<const N: usize>() -> Vec<SquareMatrix<Complexes<R>, N>> {
        let entry = |value: Complex<R>, i: usize, j: usize, mirrored: Complex<R>| {
            SquareMatrix::<Complexes<R>, N>::from_fn(move |r, c| {
                if (r, c) == (i, j) {
                    value.clone()
                } else if (r, c) == (j, i) {
                    mirrored.clone()
                } else {
                    Complex::zero()
                }
            })
        };
        let pairs = || (0..N).flat_map(|i| (i + 1..N).map(move |j| (i, j)));
        let real = pairs().map(|(i, j)| {
            entry(
                Complex::one(),
                i,
                j,
                Complex::from_real(R::negate(R::one())),
            )
        });
        let imaginary = pairs().map(|(i, j)| entry(Complex::i(), i, j, Complex::i()));
        real.chain(imaginary).collect()
    }

    /// The real and imaginary parts of the entries above the diagonal, in the
    /// order of [`offdiagonal_basis`](Self::offdiagonal_basis).
    fn offdiagonal_coordinates<const N: usize>(
        matrix: &SquareMatrix<Complexes<R>, N>,
    ) -> Vec<RingElem<R>> {
        let pairs = || (0..N).flat_map(|i| (i + 1..N).map(move |j| (i, j)));
        pairs()
            .map(|(i, j)| matrix.entry(i, j).real().clone())
            .chain(pairs().map(|(i, j)| matrix.entry(i, j).imaginary().clone()))
            .collect()
    }

    fn scale_complex<const N: usize>(
        scalar: &RingElem<R>,
        matrix: &SquareMatrix<Complexes<R>, N>,
    ) -> SquareMatrix<Complexes<R>, N> {
        matrix.map(|entry| {
            Complex::new(
                R::multiply(scalar.clone(), entry.real().clone()),
                R::multiply(scalar.clone(), entry.imaginary().clone()),
            )
        })
    }
}

impl<R: CommutativeRing> AlgebraForm for SkewHermitian<R> {
    type Scalars = R;
    type Entries = Complexes<R>;

    fn dimension(n: usize) -> usize {
        n * n
    }

    fn contains<const N: usize>(matrix: &SquareMatrix<Complexes<R>, N>) -> bool {
        matrix.adjoint() == -matrix.clone()
    }

    fn scale<const N: usize>(
        scalar: &RingElem<R>,
        matrix: &SquareMatrix<Complexes<R>, N>,
    ) -> SquareMatrix<Complexes<R>, N> {
        Self::scale_complex(scalar, matrix)
    }

    /// The off-diagonal matrices of the two kinds, then `i E_{kk}`.
    fn basis<const N: usize>() -> Vec<SquareMatrix<Complexes<R>, N>> {
        let diagonal = (0..N).map(|k| {
            SquareMatrix::from_fn(|r, c| {
                if (r, c) == (k, k) {
                    Complex::i()
                } else {
                    Complex::zero()
                }
            })
        });
        Self::offdiagonal_basis()
            .into_iter()
            .chain(diagonal)
            .collect()
    }

    fn coordinates<const N: usize>(matrix: &SquareMatrix<Complexes<R>, N>) -> Vec<RingElem<R>> {
        let diagonal = (0..N).map(|k| matrix.entry(k, k).imaginary().clone());
        Self::offdiagonal_coordinates(matrix)
            .into_iter()
            .chain(diagonal)
            .collect()
    }
}

impl<R: CommutativeRing> AlgebraForm for TracelessSkewHermitian<R> {
    type Scalars = R;
    type Entries = Complexes<R>;

    fn dimension(n: usize) -> usize {
        (n * n).saturating_sub(1)
    }

    fn contains<const N: usize>(matrix: &SquareMatrix<Complexes<R>, N>) -> bool {
        SkewHermitian::<R>::contains(matrix) && matrix.trace() == Complex::zero()
    }

    fn scale<const N: usize>(
        scalar: &RingElem<R>,
        matrix: &SquareMatrix<Complexes<R>, N>,
    ) -> SquareMatrix<Complexes<R>, N> {
        SkewHermitian::<R>::scale_complex(scalar, matrix)
    }

    /// The off-diagonal matrices of the two kinds, then
    /// `i (E_{kk} - E_{k+1,k+1})`.
    fn basis<const N: usize>() -> Vec<SquareMatrix<Complexes<R>, N>> {
        let diagonal = (0..N.saturating_sub(1)).map(|k| {
            SquareMatrix::from_fn(|r, c| {
                if (r, c) == (k, k) {
                    Complex::i()
                } else if (r, c) == (k + 1, k + 1) {
                    Complex::new(R::zero(), R::negate(R::one()))
                } else {
                    Complex::zero()
                }
            })
        });
        SkewHermitian::<R>::offdiagonal_basis()
            .into_iter()
            .chain(diagonal)
            .collect()
    }

    /// The coordinate of `i (E_{kk} - E_{k+1,k+1})` is the sum of the
    /// imaginary parts of the first `k + 1` diagonal entries.
    fn coordinates<const N: usize>(matrix: &SquareMatrix<Complexes<R>, N>) -> Vec<RingElem<R>> {
        let mut partial = R::zero();
        let diagonal: Vec<_> = (0..N.saturating_sub(1))
            .map(|k| {
                partial = R::add(partial.clone(), matrix.entry(k, k).imaginary().clone());
                partial.clone()
            })
            .collect();
        let mut coordinates = SkewHermitian::<R>::offdiagonal_coordinates(matrix);
        coordinates.extend(diagonal);
        coordinates
    }
}

/// An element of the classical Lie algebra of the kind `A`, an `N \times N`
/// matrix that satisfies the defining equation of the algebra.
///
/// # Mental model
///
/// A matrix with a certificate, like an element of [`MatrixGroup`]: sums,
/// scalar multiples and brackets of elements are elements, and the
/// constructor is the only place that checks.
///
/// # Examples
///
/// `\mathfrak{su}(2)` is spanned by the three matrices `i \sigma_x`,
/// `i \sigma_y`, `i \sigma_z` over the integers, and a Hermitian matrix is
/// not in it:
///
/// ```
/// use eqn_algebra::lie::classical::{LieMatrices, TracelessSkewHermitian};
/// use eqn_algebra::matrix::square::SquareMatrix;
/// use eqn_algebra::number::{ZAdd, ZMul};
/// use eqn_algebra::ring::complex::Complex;
/// use eqn_core::set::Z;
///
/// type Integers = (ZAdd, ZMul);
///
/// let c = |re: i32, im: i32| Complex::<Integers>::new(Z::from(re), Z::from(im));
///
/// let skew = SquareMatrix::from_rows([[c(0, 1), c(0, 0)], [c(0, 0), c(0, -1)]]);
/// assert!(LieMatrices::<TracelessSkewHermitian<Integers>, 2>::new(skew).is_some());
///
/// let hermitian = SquareMatrix::from_rows([[c(1, 0), c(0, 0)], [c(0, 0), c(-1, 0)]]);
/// assert!(LieMatrices::<TracelessSkewHermitian<Integers>, 2>::new(hermitian).is_none());
/// ```
///
/// # See also
///
/// [`MatrixLieAlgebra`] for the algebra structure.
#[derive_where::derive_where(Clone, Debug, Eq, PartialEq; SquareMatrix<A::Entries, N>)]
pub struct LieMatrices<A: AlgebraForm, const N: usize>(SquareMatrix<A::Entries, N>);

impl<A: AlgebraForm, const N: usize> LieMatrices<A, N> {
    /// The matrix as an element of the algebra, or `None` when it does not
    /// satisfy the defining equation.
    pub fn new(matrix: SquareMatrix<A::Entries, N>) -> Option<Self> {
        A::contains(&matrix).then_some(Self(matrix))
    }

    /// The zero matrix.
    pub fn zero() -> Self {
        Self(SquareMatrix::zero())
    }

    /// The element as a matrix.
    pub fn as_matrix(&self) -> &SquareMatrix<A::Entries, N> {
        &self.0
    }

    /// The element as a matrix, by value.
    pub fn into_matrix(self) -> SquareMatrix<A::Entries, N> {
        self.0
    }

    /// The basis of the algebra over its scalars.
    pub fn basis() -> Vec<Self> {
        A::basis().into_iter().map(Self).collect()
    }

    /// The coordinates in the basis of [`basis`](Self::basis).
    pub fn coordinates(&self) -> Vec<RingElem<A::Scalars>> {
        A::coordinates(&self.0)
    }

    /// The combination `\sum_a c_a e_a` of the basis with the given
    /// coefficients.
    ///
    /// # Panics
    ///
    /// If there are not as many coefficients as the dimension.
    pub fn from_coordinates(coordinates: &[RingElem<A::Scalars>]) -> Self {
        assert_eq!(
            coordinates.len(),
            A::dimension(N),
            "an element has one coordinate for each basis element"
        );
        let mut sum = SquareMatrix::zero();
        for (coordinate, basis) in coordinates.iter().zip(A::basis::<N>()) {
            sum = sum + A::scale(coordinate, &basis);
        }
        Self(sum)
    }

    fn sum(self, other: Self) -> Self {
        Self(self.0 + other.0)
    }

    fn negative(self) -> Self {
        Self(-self.0)
    }

    fn commutator(self, other: Self) -> Self {
        let (a, b) = (self.0, other.0);
        Self(a.clone() * b.clone() + (-(b * a)))
    }
}

impl<A: AlgebraForm, const N: usize> Set for LieMatrices<A, N> {}

/// Addition of the classical Lie algebra `A`, the matrix sum.
#[derive(BinaryOperator)]
#[operator(
    domain = LieMatrices<A, N>,
    symbol = "+",
    apply = LieMatrices::sum,
    identity = LieMatrices::zero(),
    inverse = LieMatrices::negative,
    inverse_symbol = "-",
    associative,
    commutative
)]
pub struct LieMatricesAdd<A: AlgebraForm, const N: usize>(PhantomData<A>);

/// The Lie algebra of `N \times N` matrices of the kind `A`: a module over
/// the scalars of `A`, with the commutator for a bracket.
///
/// # Examples
///
/// The structure constants of `\mathfrak{su}(3)` over the integers, in the
/// basis that [`TracelessSkewHermitian`] fixes, satisfy the Jacobi
/// identity, and the algebra has rank `N^2 - 1`:
///
/// ```
/// use eqn_algebra::lie::classical::{MatrixLieAlgebra, TracelessSkewHermitian};
/// use eqn_algebra::number::{ZAdd, ZMul};
///
/// type Su3 = MatrixLieAlgebra<TracelessSkewHermitian<(ZAdd, ZMul)>, 3>;
///
/// let constants = Su3::structure_constants();
/// assert_eq!(constants.dimension(), 8);
/// assert!(constants.is_alternating());
/// assert!(constants.satisfies_jacobi());
/// ```
///
/// # See also
///
/// [`Commutator`](super::Commutator) for the algebra of all matrices.
pub struct MatrixLieAlgebra<A: AlgebraForm, const N: usize>(PhantomData<A>);

impl<A: AlgebraForm, const N: usize> Module for MatrixLieAlgebra<A, N> {
    type Scalars = A::Scalars;
    type Domain = LieMatrices<A, N>;
    type Addition = LieMatricesAdd<A, N>;

    fn scale(scalar: ModuleScalar<Self>, value: ModuleElem<Self>) -> ModuleElem<Self> {
        LieMatrices(A::scale(&scalar, &value.0))
    }
}

impl<A: AlgebraForm, const N: usize> LieAlgebra for MatrixLieAlgebra<A, N> {
    fn bracket(a: ModuleElem<Self>, b: ModuleElem<Self>) -> ModuleElem<Self> {
        a.commutator(b)
    }
}

impl<A: AlgebraForm, const N: usize> MatrixLieAlgebra<A, N> {
    /// The structure constants in the basis of [`LieMatrices::basis`].
    pub fn structure_constants() -> StructureConstants<A::Scalars> {
        let basis = LieMatrices::<A, N>::basis();
        let brackets: Vec<Vec<Vec<RingElem<A::Scalars>>>> = basis
            .iter()
            .map(|a| {
                basis
                    .iter()
                    .map(|b| a.clone().commutator(b.clone()).coordinates())
                    .collect()
            })
            .collect();
        StructureConstants::new(basis.len(), |a, b, c| brackets[a][b][c].clone())
    }
}

impl<A: AlgebraForm, const N: usize> Add for LieMatrices<A, N> {
    type Output = Self;

    fn add(self, other: Self) -> Self {
        self.sum(other)
    }
}

impl<A: AlgebraForm, const N: usize> Neg for LieMatrices<A, N> {
    type Output = Self;

    fn neg(self) -> Self {
        self.negative()
    }
}

impl<K: GroupForm, const N: usize> Mul for MatrixGroup<K, N> {
    type Output = Self;

    fn mul(self, other: Self) -> Self {
        self.compose(other)
    }
}

#[cfg(test)]
mod tests {
    use eqn_core::set::Z;

    use super::*;
    use crate::group::Group;
    use crate::monoid::Monoid;
    use crate::number::{Q, QAdd, QMul, ZAdd, ZMul};
    use crate::ring::Ring;

    type Integers = (ZAdd, ZMul);
    type Rationals = (QAdd, QMul);

    fn q(text: &str) -> Q {
        text.parse().unwrap()
    }

    fn gaussian(real: &str, imaginary: &str) -> Complex<Rationals> {
        Complex::new(q(real), q(imaginary))
    }

    fn rotation(cos: &str, sin: &str) -> MatrixGroup<SpecialOrthogonal<Rationals>, 2> {
        MatrixGroup::new(SquareMatrix::from_rows([
            [q(cos), Rationals::negate(q(sin))],
            [q(sin), q(cos)],
        ]))
        .unwrap()
    }

    /// Rotations of the plane by the Pythagorean angles.
    fn rotations() -> Vec<MatrixGroup<SpecialOrthogonal<Rationals>, 2>> {
        vec![
            rotation("1", "0"),
            rotation("0", "1"),
            rotation("3/5", "4/5"),
            rotation("5/13", "-12/13"),
            rotation("-8/17", "15/17"),
        ]
    }

    #[test]
    fn plane_rotations_satisfy_the_group_laws() {
        type Rotations = SO<Rationals, 2>;

        for a in rotations() {
            assert_eq!(Rotations::apply(a.clone(), Rotations::identity()), a);
            assert_eq!(Rotations::apply(Rotations::identity(), a.clone()), a);
            assert_eq!(
                Rotations::apply(a.clone(), Rotations::inverse(a.clone())),
                Rotations::identity()
            );
            assert_eq!(
                Rotations::apply(Rotations::inverse(a.clone()), a.clone()),
                Rotations::identity()
            );
            for b in rotations() {
                assert_eq!(
                    Rotations::apply(a.clone(), b.clone()),
                    Rotations::apply(b.clone(), a.clone())
                );
                for c in rotations() {
                    assert_eq!(
                        Rotations::apply(Rotations::apply(a.clone(), b.clone()), c.clone()),
                        Rotations::apply(a.clone(), Rotations::apply(b.clone(), c.clone()))
                    );
                }
            }
        }
    }

    #[test]
    fn space_rotations_do_not_commute() {
        type Rotations = SO<Rationals, 3>;

        let about_z =
            MatrixGroup::<SpecialOrthogonal<Rationals>, 3>::new(SquareMatrix::from_rows([
                [q("3/5"), q("-4/5"), q("0")],
                [q("4/5"), q("3/5"), q("0")],
                [q("0"), q("0"), q("1")],
            ]))
            .unwrap();
        let about_x =
            MatrixGroup::<SpecialOrthogonal<Rationals>, 3>::new(SquareMatrix::from_rows([
                [q("1"), q("0"), q("0")],
                [q("0"), q("5/13"), q("-12/13")],
                [q("0"), q("12/13"), q("5/13")],
            ]))
            .unwrap();

        assert_ne!(
            Rotations::apply(about_z.clone(), about_x.clone()),
            Rotations::apply(about_x, about_z)
        );
    }

    #[test]
    fn a_matrix_is_in_a_group_exactly_when_it_satisfies_the_equation() {
        let reflection =
            || SquareMatrix::<Rationals, 2>::from_rows([[q("0"), q("1")], [q("1"), q("0")]]);
        let dilation =
            || SquareMatrix::<Rationals, 2>::from_rows([[q("2"), q("0")], [q("0"), q("1/2")]]);

        assert!(MatrixGroup::<Orthogonal<Rationals>, 2>::new(reflection()).is_some());
        assert!(MatrixGroup::<SpecialOrthogonal<Rationals>, 2>::new(reflection()).is_none());
        assert!(MatrixGroup::<Orthogonal<Rationals>, 2>::new(dilation()).is_none());
    }

    #[test]
    fn the_integer_orthogonal_group_is_the_signed_permutation_matrices() {
        let candidates: Vec<[[i32; 2]; 2]> = (-1..=1)
            .flat_map(|a| {
                (-1..=1).flat_map(move |b| {
                    (-1..=1).flat_map(move |c| (-1..=1).map(move |d| [[a, b], [c, d]]))
                })
            })
            .collect();
        let members = candidates
            .iter()
            .filter(|rows| {
                MatrixGroup::<Orthogonal<Integers>, 2>::new(SquareMatrix::from_rows(
                    rows.map(|row| row.map(Z::from)),
                ))
                .is_some()
            })
            .count();
        // Two choices of the permutation, four of the signs.
        assert_eq!(members, 8);
    }

    #[test]
    fn special_unitary_matrices_over_the_gaussian_rationals_satisfy_the_group_laws() {
        type Su2 = SU<Rationals, 2>;

        let element = |a: Complex<Rationals>, b: Complex<Rationals>| {
            // The matrix [[a, b], [-conj(b), conj(a)]] has determinant |a|^2 +
            // |b|^2.
            let negated_conjugate = Complexes::<Rationals>::negate(b.clone().conjugate());
            MatrixGroup::<SpecialUnitary<Rationals>, 2>::new(SquareMatrix::from_rows([
                [a.clone(), b],
                [negated_conjugate, a.conjugate()],
            ]))
            .unwrap()
        };
        let elements = vec![
            element(gaussian("1", "0"), gaussian("0", "0")),
            element(gaussian("0", "1"), gaussian("0", "0")),
            element(gaussian("3/5", "0"), gaussian("0", "4/5")),
            element(gaussian("0", "5/13"), gaussian("12/13", "0")),
            element(gaussian("1/3", "2/3"), gaussian("2/3", "0")),
        ];

        for a in &elements {
            assert_eq!(
                Su2::apply(a.clone(), Su2::inverse(a.clone())),
                Su2::identity()
            );
            for b in &elements {
                let ab = Su2::apply(a.clone(), b.clone());
                assert_eq!(
                    MatrixGroup::<SpecialUnitary<Rationals>, 2>::new(ab.as_matrix().clone()),
                    Some(ab.clone())
                );
                for c in &elements {
                    assert_eq!(
                        Su2::apply(Su2::apply(a.clone(), b.clone()), c.clone()),
                        Su2::apply(a.clone(), Su2::apply(b.clone(), c.clone()))
                    );
                }
            }
        }
    }

    #[test]
    fn a_unitary_matrix_of_determinant_i_is_in_u_and_not_in_su() {
        let matrix = || {
            SquareMatrix::<Complexes<Rationals>, 2>::from_rows([
                [gaussian("0", "1"), gaussian("0", "0")],
                [gaussian("0", "0"), gaussian("1", "0")],
            ])
        };
        assert!(MatrixGroup::<Unitary<Rationals>, 2>::new(matrix()).is_some());
        assert!(MatrixGroup::<SpecialUnitary<Rationals>, 2>::new(matrix()).is_none());
    }

    #[test]
    fn the_cayley_transform_of_a_skew_symmetric_matrix_is_a_rotation() {
        let skew = LieMatrices::<SkewSymmetric<Rationals>, 2>::new(SquareMatrix::from_rows([
            [q("0"), q("1/2")],
            [q("-1/2"), q("0")],
        ]))
        .unwrap();

        // With t = 1/2 the transform has cos = (1 - t^2)/(1 + t^2) = 3/5.
        assert_eq!(
            MatrixGroup::<SpecialOrthogonal<Rationals>, 2>::cayley(&skew),
            Some(rotation("3/5", "4/5"))
        );
    }

    #[test]
    fn the_cayley_transform_lands_in_the_special_orthogonal_group_in_dimension_three() {
        let skew = LieMatrices::<SkewSymmetric<Rationals>, 3>::from_coordinates(&[
            q("1"),
            q("-2/3"),
            q("5"),
        ]);
        let rotation = MatrixGroup::<SpecialOrthogonal<Rationals>, 3>::cayley(&skew).unwrap();

        assert_eq!(rotation.as_matrix().determinant(), q("1"));
    }

    // ------------------------------------------------------------------
    // Algebras
    // ------------------------------------------------------------------

    fn coordinates_of<A: AlgebraForm<Scalars = Integers>, const N: usize>(seed: i32) -> Vec<Z> {
        (0..A::dimension(N) as i32)
            .map(|k| Z::from((seed * (k + 2)) % 7 - 3))
            .collect()
    }

    fn elements<A: AlgebraForm<Scalars = Integers>, const N: usize>() -> Vec<LieMatrices<A, N>> {
        (1..=4)
            .map(|seed| LieMatrices::from_coordinates(&coordinates_of::<A, N>(seed)))
            .collect()
    }

    /// Checks, for one algebra, the laws of a Lie algebra on samples.
    macro_rules! lie_algebra_laws {
        ($name:ident, $kind:ty, $n:literal) => {
            mod $name {
                use super::*;

                type Algebra = MatrixLieAlgebra<$kind, $n>;

                #[test]
                fn the_bracket_is_alternating_bilinear_and_satisfies_the_jacobi_identity() {
                    let samples = elements::<$kind, $n>();
                    let zero = LieMatrices::<$kind, $n>::zero();
                    let scalar = Z::from(3);
                    for a in &samples {
                        assert_eq!(Algebra::bracket(a.clone(), a.clone()), zero);
                        for b in &samples {
                            assert_eq!(
                                Algebra::bracket(a.clone(), b.clone()),
                                -Algebra::bracket(b.clone(), a.clone())
                            );
                            assert_eq!(
                                Algebra::bracket(
                                    Algebra::scale(scalar.clone(), a.clone()),
                                    b.clone()
                                ),
                                Algebra::scale(
                                    scalar.clone(),
                                    Algebra::bracket(a.clone(), b.clone())
                                )
                            );
                            for c in &samples {
                                assert_eq!(
                                    Algebra::bracket(a.clone() + b.clone(), c.clone()),
                                    Algebra::bracket(a.clone(), c.clone())
                                        + Algebra::bracket(b.clone(), c.clone())
                                );
                                let jacobi = Algebra::bracket(
                                    a.clone(),
                                    Algebra::bracket(b.clone(), c.clone()),
                                ) + Algebra::bracket(
                                    b.clone(),
                                    Algebra::bracket(c.clone(), a.clone()),
                                ) + Algebra::bracket(
                                    c.clone(),
                                    Algebra::bracket(a.clone(), b.clone()),
                                );
                                assert_eq!(jacobi, zero);
                            }
                        }
                    }
                }

                #[test]
                fn the_commutator_of_two_elements_satisfies_the_defining_equation() {
                    let samples = elements::<$kind, $n>();
                    for a in &samples {
                        for b in &samples {
                            let bracket = Algebra::bracket(a.clone(), b.clone());
                            assert!(LieMatrices::<$kind, $n>::new(bracket.into_matrix()).is_some());
                        }
                    }
                }

                #[test]
                fn coordinates_are_the_inverse_of_taking_a_combination_of_the_basis() {
                    for seed in 1..=4 {
                        let coordinates = coordinates_of::<$kind, $n>(seed);
                        let element = LieMatrices::<$kind, $n>::from_coordinates(&coordinates);
                        assert!(
                            LieMatrices::<$kind, $n>::new(element.as_matrix().clone()).is_some()
                        );
                        assert_eq!(element.coordinates(), coordinates);
                    }
                    for (index, basis) in LieMatrices::<$kind, $n>::basis().into_iter().enumerate()
                    {
                        let unit: Vec<Z> = (0..<$kind as AlgebraForm>::dimension($n))
                            .map(|k| Z::from(i32::from(k == index)))
                            .collect();
                        assert_eq!(basis.coordinates(), unit);
                    }
                }

                #[test]
                fn the_dimension_is_the_number_of_basis_matrices() {
                    assert_eq!(
                        LieMatrices::<$kind, $n>::basis().len(),
                        <$kind as AlgebraForm>::dimension($n)
                    );
                }

                #[test]
                fn the_structure_constants_describe_the_commutator() {
                    let constants = Algebra::structure_constants();
                    assert!(constants.is_alternating());
                    assert!(constants.satisfies_jacobi());

                    let samples = elements::<$kind, $n>();
                    for a in &samples {
                        for b in &samples {
                            assert_eq!(
                                constants.bracket(&a.coordinates(), &b.coordinates()),
                                Algebra::bracket(a.clone(), b.clone()).coordinates()
                            );
                        }
                    }
                }
            }
        };
    }

    lie_algebra_laws!(so_three, SkewSymmetric<Integers>, 3);
    lie_algebra_laws!(so_four, SkewSymmetric<Integers>, 4);
    lie_algebra_laws!(u_two, SkewHermitian<Integers>, 2);
    lie_algebra_laws!(su_two, TracelessSkewHermitian<Integers>, 2);
    lie_algebra_laws!(su_three, TracelessSkewHermitian<Integers>, 3);

    #[test]
    fn the_so_three_structure_constants_are_the_cross_product() {
        let constants = MatrixLieAlgebra::<SkewSymmetric<Integers>, 3>::structure_constants();

        // The basis is E_01 - E_10, E_02 - E_20, E_12 - E_21, so
        // [e_0, e_2] = e_1 and its cyclic images, up to the order of the basis.
        assert_eq!(constants.constant(0, 2, 1), &Z::from(1));
        assert_eq!(constants.constant(2, 1, 0), &Z::from(1));
        assert_eq!(constants.constant(1, 0, 2), &Z::from(1));
        assert_eq!(constants.constant(0, 1, 2), &Z::from(-1));
    }

    #[test]
    fn the_killing_form_of_su_three_is_six_times_the_trace_form_on_an_off_diagonal_basis_matrix() {
        let constants =
            MatrixLieAlgebra::<TracelessSkewHermitian<Integers>, 3>::structure_constants();
        let form = constants.killing_form();
        // K(X, Y) = 2 N tr(X Y) and tr((E_01 - E_10)^2) = -2.
        assert_eq!(form[0][0], Z::from(-12));
        assert_eq!(form[0][1], Z::from(0));
    }

    #[test]
    fn the_su_two_brackets_are_twice_the_cyclic_brackets_of_the_basis() {
        let su = MatrixLieAlgebra::<TracelessSkewHermitian<Integers>, 2>::structure_constants();

        // In the basis A = E_01 - E_10, B = i (E_01 + E_10), C = i (E_00 -
        // E_11), [A, B] = 2 C, [B, C] = 2 A and [C, A] = 2 B.
        assert_eq!(su.constant(0, 1, 2), &Z::from(2));
        assert_eq!(su.constant(1, 2, 0), &Z::from(2));
        assert_eq!(su.constant(2, 0, 1), &Z::from(2));
    }
}
