---
default: minor
---

# Lattice expressions and rewriters

`eqn_algebra::lattice::LatticeExpr` writes joins `a | b`, meets `a & b` and complements `~a` over any lattice, and three rewriters normalize it with the laws their lattice declares: `LatticeRewriter` (associativity, commutativity, idempotence, absorption), `DistributiveLatticeRewriter` (a reduced join of meets) and `BooleanRewriter` (the Blake canonical form, the join of all prime implicants). The truth values are now the set `Truth`, written `0` and `1`, in place of `bool`.
