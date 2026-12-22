---
default: minor
---

# Lie algebras and the classical matrix groups

`eqn_algebra::lie` has the trait `LieAlgebra` (a module with a bracket) and
`Commutator<A>`, the Lie algebra of any associative algebra, so
`Commutator<MatrixRing<R, N>>` is `gl_N(R)`.

`eqn_algebra::lie::classical` has the groups `O`, `SO`, `U` and `SU` over any
commutative ring, as groups that every group rewriter and solver applies to:
an element is a matrix that passes `M^* M = 1` (and `det M = 1` for the
special groups) at construction. `MatrixGroup::cayley` turns an element of the
Lie algebra into a group element with exact entries, so rotations with
rational `cos` and `sin` come from skew-symmetric rational matrices. The Lie
algebras `so(N)`, `u(N)` and `su(N)` are modules over `R` with the commutator
as bracket, in bases whose coordinates need no division, and
`MatrixLieAlgebra::structure_constants` computes the table, with
`StructureConstants::{satisfies_jacobi, killing_form}` in
`eqn_algebra::lie::structure`.

`SquareMatrix` gained `determinant` over any commutative ring, `inverse` over
a field, `adjoint` over `R[i]` and `from_fn`.
