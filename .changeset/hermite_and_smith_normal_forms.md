---
default: minor
---

# Hermite and Smith normal forms

`Matrix::hermite_decomposition` gives `H = U A` over a Euclidean domain
with `U` invertible and `H` the Hermite normal form of `A`: row echelon,
with normalized pivots and reduced entries above them. Over `Z`,
`[[6, 4], [10, 15], [4, 6]]` reduces to `[[2, 3], [0, 5], [0, 0]]`, and two
matrices of one shape reduce to the same form exactly when their rows span
the same lattice.

`Matrix::smith_decomposition` gives `D = U A V` with `U` and `V` invertible
and `D` diagonal, each diagonal entry dividing the next.
`SmithDecomposition::invariant_factors` lists the nonzero ones:
`[[2, 4, 4], [-6, 6, 12], [10, 4, 16]]` has `2, 2, 156`, and over `F[x]`
the last invariant factor of `x I - A` is the minimal polynomial of `A`.

Both forms are normal forms in the sense of `eqn_core::quotient`:
`HermiteNormalForm<R>` and `SmithNormalForm<R>` implement
`NormalForm<Matrix<R>>`, and `Matrix<R>` is now a `Set`, so
`Quotient<Matrix<R>, HermiteNormalForm<R>>` is the set of row lattices.

A Hermite normal form needs one remainder chosen in each residue class,
which `EuclideanDomain::div_rem` does not promise. The new trait
`eqn_algebra::ring::domain::ResidueSystem` adds `div_residue` for that
choice, implemented for `Z` (nonnegative remainders), every field, and
`F[x]`.
