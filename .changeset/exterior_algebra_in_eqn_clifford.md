---
default: minor
---

# Exterior algebras in the new experimental eqn-clifford crate

`eqn-clifford` adds the `Clifford` trait, the Clifford algebras of a module with a quadratic form, and `ExteriorAlgebra<R>`, its instance for the zero quadratic form on the free module on symbols over a commutative ring `R`. Elements are sums of blades with coefficients in `R`, and `ExteriorAlgebra::wedge` multiplies them with the sign of the permutation that sorts the generators.
