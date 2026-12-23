---
default: minor
---

# Front doors for expand, collect, factor, cancel and apart

`eqn_poly::manipulate` adds `Expand::expand`, `Collect::collect` and
`Factor::factor` on `RingExpr`, each evaluating the expression to its
`Polynomial` and writing it back as a multiplied-out sum, a sum grouped by the
powers of one symbol, or a product of irreducible factors. `Fraction::cancel`
reduces a fraction to lowest terms, and `Fraction::apart` splits a fraction
over a Euclidean domain with unique factorization (such as `Q[x]`, `F_p[x]` or
`Z`) into `PartialFractions`, in the new module `eqn_algebra::field::partial`.
`EuclideanDomain` gains the defaulted method `extended_gcd`.
