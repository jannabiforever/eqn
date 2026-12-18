---
default: minor
---

# The rings `R[i]` and `M_N(R)`

`eqn_algebra::ring::complex` adjoins a square root of `-1` to a commutative
ring: `Complex<R>` is an element `a + b i`, with `conjugate` and `norm`, and
`Complexes<R>` is the commutative ring `R[i]`. Over the integers these are the
Gaussian integers.

`eqn_algebra::matrix::square` has the square matrices of one size:
`SquareMatrix<R, N>` with `trace`, `transpose`, `map` and `apply` on columns,
and `MatrixRing<R, N>`, a ring, and an algebra over `R` when `R` is
commutative.
