---
default: minor
---

# Blades over any ordered generators

In `eqn-clifford`, `Blade<B>` now holds generators of any ordered type `B`
instead of symbols only, and a `QuadraticForm` names its generators with the
associated type `Generator`. `Multivector`, `ZeroForm` and `ExteriorAlgebra`
take the generator type as a second parameter that defaults to symbols.
`Blade::alternating` sorts a sequence of generators into a sign and a blade,
and `CliffordAlgebra::lift` is the homomorphism to another Clifford algebra of
the same vectors.

`eqn-physics` makes `MinkowskiSpace` a quadratic form on the four axes, with
`SpacetimeAlgebra<R>` as its Clifford algebra, and `DiracAlgebra::represent`
sends the spacetime algebra to the Dirac matrices.

`eqn-diffgeom` sorts wedge factors and merges like terms through blades. Its
API and results are unchanged, and it now depends on `eqn-clifford`.
