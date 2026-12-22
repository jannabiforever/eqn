//! Lie algebras, and the classical matrix groups they are the tangent
//! spaces of.
//!
//! A Lie algebra is a module with a bracket in place of a product: bilinear,
//! alternating, and obeying the Jacobi identity. The bracket is what is
//! left of a group when only its infinitesimal behaviour near the identity
//! is kept, so the same module holds a group and its algebra side by side:
//! `SO(N)` and `\mathfrak{so}(N)`, `SU(N)` and `\mathfrak{su}(N)`.
//!
//! # Mental model
//!
//! A matrix group is a set of matrices that is closed under products and
//! inverses because of an equation they satisfy: `U^\dagger U = 1`,
//! `\det U = 1`. The Lie algebra is the set of matrices `X` that satisfy
//! the same equation to first order, `X^\dagger + X = 0`, `\operatorname{tr}
//! X = 0`. Linear conditions are what make it a module, and the commutator
//! `X Y - Y X` is what keeps it closed.
//!
//! # Why this shape
//!
//! Every element of a classical group or algebra is a matrix that satisfies
//! a defining equation, so each set is a type whose only constructor
//! checks the equation: an element cannot be built that is outside the
//! set, and the operations need no check. The type of the entries is the
//! type of the scalars, so the same code is `SO(3)` over the rationals,
//! over a prime field, and over the integers, wherever the ring is
//! commutative; nothing in it asks for real numbers. A rotation by an
//! angle is then an exact matrix with `\cos^2 + \sin^2 = 1` checked by the
//! equation that defines the group, not assumed.
//!
//! A bracket is a trait, [`LieAlgebra`], on top of [`Module`], and the
//! commutator of any associative algebra is one by an adapter,
//! [`Commutator`], so the theorem "an associative algebra is a Lie algebra"
//! is an impl that the compiler checks.
//!
//! # Examples
//!
//! Rotations of the plane with exact rational entries. The group laws are
//! those of [`Group`](crate::group::Group), and a matrix that is not in the
//! group is refused:
//!
//! ```
//! use eqn_algebra::group::Group;
//! use eqn_algebra::lie::classical::{MatrixGroup, SO};
//! use eqn_algebra::matrix::square::SquareMatrix;
//! use eqn_algebra::monoid::Monoid;
//! use eqn_algebra::number::{Q, QAdd, QMul};
//! use eqn_algebra::ring::Ring;
//!
//! type Rationals = (QAdd, QMul);
//! type Rotations = SO<Rationals, 2>;
//!
//! let q = |text: &str| text.parse::<Q>().unwrap();
//! let rotation = |c: &str, s: &str| {
//!     MatrixGroup::new(SquareMatrix::from_rows([
//!         [q(c), Rationals::negate(q(s))],
//!         [q(s), q(c)],
//!     ]))
//! };
//!
//! // cos = 3/5 and sin = 4/5 satisfy cos^2 + sin^2 = 1.
//! let a = rotation("3/5", "4/5").unwrap();
//! let b = rotation("5/13", "12/13").unwrap();
//! let ab = Rotations::apply(a.clone(), b.clone());
//! assert_eq!(ab, rotation("-33/65", "56/65").unwrap());
//! assert_eq!(Rotations::apply(ab, Rotations::inverse(b)), a);
//!
//! // 1/2 and 1/2 do not.
//! assert!(rotation("1/2", "1/2").is_none());
//! ```
//!
//! A Lie algebra with its structure constants. In the basis
//! `e_0 = E_{01} - E_{10}`, `e_1 = E_{02} - E_{20}`, `e_2 = E_{12} - E_{21}`
//! of `\mathfrak{so}(3)` the brackets are `0` and `\pm 1`, as for the cross
//! product, and the Jacobi identity holds for every triple of basis
//! elements:
//!
//! ```
//! use eqn_algebra::lie::classical::{MatrixLieAlgebra, SkewSymmetric};
//! use eqn_algebra::number::{Q, QAdd, QMul};
//!
//! type So3 = MatrixLieAlgebra<SkewSymmetric<(QAdd, QMul)>, 3>;
//!
//! let constants = So3::structure_constants();
//! assert_eq!(constants.dimension(), 3);
//! assert_eq!(constants.constant(0, 2, 1), &"1".parse::<Q>().unwrap());
//! assert!(constants.satisfies_jacobi());
//! ```
//!
//! # See also
//!
//! [`classical`] for the groups and algebras, [`structure`] for structure
//! constants, [`Module`] and [`Algebra`](crate::algebra::Algebra) for what a
//! Lie algebra is built on, and [`square`](crate::matrix::square) for the
//! matrices.

use std::marker::PhantomData;

use crate::algebra::Algebra;
use crate::module::{Module, ModuleElem, ModuleScalar};
use crate::ring::{CommutativeRing, SemiRing};

/// The classical groups `O(N)`, `SO(N)`, `U(N)`, `SU(N)` and their algebras.
pub mod classical;
/// The Hermitian generators of `SU(N)` by Gell-Mann.
pub mod gell_mann;
/// Structure constants of a Lie algebra with a chosen basis.
pub mod structure;

/// A Lie algebra over a commutative ring: a module with a bilinear bracket
/// `[x, y]` that is alternating, `[x, x] = 0`, and satisfies the Jacobi
/// identity
/// `[x, [y, z]] + [y, [z, x]] + [z, [x, y]] = 0`.
///
/// The bracket is not an associative operation, so it is not a
/// [`BinaryOperator`](eqn_core::op::BinaryOperator); it is a method, and the
/// laws are the contract that each instance's tests cover.
///
/// # Mental model
///
/// The commutator of a product that does not commute, with the product
/// forgotten: `[x, y]` measures how far `x` and `y` are from commuting. An
/// algebra with a zero bracket is abelian, and the more the bracket
/// deviates from zero, the more the group it comes from fails to
/// commute.
///
/// # Why this shape
///
/// The scalars are a commutative ring because the bracket is bilinear
/// over them, which needs a scalar to pass from one argument to the other.
/// Alternation, rather than anticommutativity, is the law that holds over
/// every ring: it implies `[x, y] = -[y, x]`, and the converse fails where
/// `2` is a zero divisor.
///
/// # Examples
///
/// The commutator of the `2 \times 2` integer matrices:
///
/// ```
/// use eqn_algebra::lie::{Commutator, LieAlgebra};
/// use eqn_algebra::matrix::square::{MatrixRing, SquareMatrix};
/// use eqn_algebra::number::{ZAdd, ZMul};
/// use eqn_core::set::Z;
///
/// type Gl2 = Commutator<MatrixRing<(ZAdd, ZMul), 2>>;
///
/// let e = SquareMatrix::from_rows([[Z::from(0), Z::from(1)], [Z::from(0), Z::from(0)]]);
/// let f = SquareMatrix::from_rows([[Z::from(0), Z::from(0)], [Z::from(1), Z::from(0)]]);
///
/// // [e, f] = h, the diagonal matrix diag(1, -1).
/// assert_eq!(Gl2::bracket(e, f).to_string(), "[[1, 0], [0, -1]]");
/// ```
///
/// # See also
///
/// [`Commutator`] for the Lie algebra of an associative algebra, and
/// [`classical`] for the algebras of the classical groups.
pub trait LieAlgebra: Module<Scalars: CommutativeRing> {
    /// The bracket `[a, b]`.
    fn bracket(a: ModuleElem<Self>, b: ModuleElem<Self>) -> ModuleElem<Self>;
}

/// The Lie algebra of an associative algebra `A`, with the commutator
/// `[a, b] = a b - b a` as the bracket and the module structure of `A`.
///
/// For the matrices `M_N(R)` it is `\mathfrak{gl}_N(R)`.
pub struct Commutator<A: Algebra>(PhantomData<A>);

impl<A: Algebra> Module for Commutator<A> {
    type Scalars = <A as Module>::Scalars;
    type Domain = <A as SemiRing>::Domain;
    type Addition = <A as SemiRing>::Addition;

    fn scale(scalar: ModuleScalar<Self>, value: ModuleElem<Self>) -> ModuleElem<Self> {
        <A as Module>::scale(scalar, value)
    }
}

impl<A: Algebra> LieAlgebra for Commutator<A> {
    fn bracket(a: ModuleElem<Self>, b: ModuleElem<Self>) -> ModuleElem<Self> {
        A::add(
            A::multiply(a.clone(), b.clone()),
            A::negate(A::multiply(b, a)),
        )
    }
}

#[cfg(test)]
mod tests {
    use eqn_core::set::Z;

    use super::*;
    use crate::matrix::square::{MatrixRing, SquareMatrix};
    use crate::number::{ZAdd, ZMul};

    type Integers = (ZAdd, ZMul);
    type Gl2 = Commutator<MatrixRing<Integers, 2>>;

    fn matrix(rows: [[i32; 2]; 2]) -> SquareMatrix<Integers, 2> {
        SquareMatrix::from_rows(rows.map(|row| row.map(Z::from)))
    }

    fn samples() -> Vec<SquareMatrix<Integers, 2>> {
        [
            [[0, 0], [0, 0]],
            [[1, 0], [0, 1]],
            [[0, 1], [0, 0]],
            [[1, 2], [3, 4]],
            [[-2, 5], [0, 7]],
        ]
        .map(matrix)
        .to_vec()
    }

    #[test]
    fn the_commutator_is_alternating_and_satisfies_the_jacobi_identity() {
        for a in samples() {
            assert_eq!(Gl2::bracket(a.clone(), a.clone()), matrix([[0, 0], [0, 0]]));
            for b in samples() {
                for c in samples() {
                    let cyclic = [
                        Gl2::bracket(a.clone(), Gl2::bracket(b.clone(), c.clone())),
                        Gl2::bracket(b.clone(), Gl2::bracket(c.clone(), a.clone())),
                        Gl2::bracket(c.clone(), Gl2::bracket(a.clone(), b.clone())),
                    ];
                    let sum = cyclic
                        .into_iter()
                        .reduce(MatrixRing::<Integers, 2>::add)
                        .unwrap();
                    assert_eq!(sum, matrix([[0, 0], [0, 0]]));
                }
            }
        }
    }

    #[test]
    fn the_commutator_is_bilinear() {
        let scalar = Z::from(3);
        for a in samples() {
            for b in samples() {
                for c in samples() {
                    assert_eq!(
                        Gl2::bracket(
                            MatrixRing::<Integers, 2>::add(a.clone(), b.clone()),
                            c.clone()
                        ),
                        MatrixRing::<Integers, 2>::add(
                            Gl2::bracket(a.clone(), c.clone()),
                            Gl2::bracket(b.clone(), c.clone())
                        )
                    );
                }
                assert_eq!(
                    Gl2::bracket(Gl2::scale(scalar.clone(), a.clone()), b.clone()),
                    Gl2::scale(scalar.clone(), Gl2::bracket(a.clone(), b.clone()))
                );
            }
        }
    }

    #[test]
    fn the_trace_of_a_bracket_vanishes() {
        for a in samples() {
            for b in samples() {
                assert_eq!(Gl2::bracket(a.clone(), b).trace(), Z::from(0));
            }
        }
    }
}
