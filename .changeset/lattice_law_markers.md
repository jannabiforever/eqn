---
default: minor
---

# Lattice law markers

New law markers in `eqn_core::op`: `Idempotent`, `Absorbs<Other>` and `DistributesOver<Other>`, and the flag `idempotent` on `#[operator(...)]`. `eqn_algebra::lattice` builds on them: `Lattice` for a pair `(Join, Meet)` whose operators declare absorption, `DistributiveLattice`, `BoundedLattice`, `ComplementedLattice` and `BooleanAlgebra`, with the instances `(Or, And)` on `bool`, `(ZMax, ZMin)` and `(NLcm, NGcd)`. `eqn_algebra::ring::IdempotentSemiRing` gives the natural order of an idempotent addition. `bool` is a `Set`.
