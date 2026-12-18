---
default: minor
---

# Clifford and exterior algebras in the new experimental eqn-clifford crate

`eqn-clifford` adds the `Clifford` trait, an algebra over a module with a quadratic form in which every vector squares to its form. `CliffordAlgebra<R, Q>` is the Clifford algebra of a `QuadraticForm` on the free module on symbols over a commutative ring `R`, with `grade_involution` and `reversion`, and `ExteriorAlgebra<R>` is the case of the zero form. Elements are multivectors, sums of blades with coefficients in `R`; the form need not be diagonal, so generators such as momenta with symbolic inner products multiply correctly.
