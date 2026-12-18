---
default: minor
---

# Dirac matrices and spinors in the new `eqn-physics` crate

The experimental, unpublished `eqn-physics` crate starts with three modules.
`lorentz` has `MinkowskiSpace<R>`, the free module on the four `Axis` with the
metric of signature `(+, -, -, -)`. `dirac` has `DiracAlgebra<R>`, the algebra
`M_4(R[i])` with the gamma matrices of the Dirac representation, `gamma5`,
slashed vectors and the Dirac adjoint; it is a `Clifford` algebra of Minkowski
space. `spinor` has `DiracSpinors<R>`, the module of columns the Dirac algebra
acts on, with the pairing `\bar{u} v` and the outer product `u \bar{v}`.
