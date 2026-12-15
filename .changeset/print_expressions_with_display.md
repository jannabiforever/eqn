---
default: minor
---

# Print expressions with `Display`

Every expression type (`MonoidExpr`, `GroupExpr`, `SemiRingExpr`, `RingExpr`,
`ElementaryExpr`, `DifferentialForm`) and `Equation` implement `Display`
whenever their constants do, in the syntax their `FromStr` reads:
`(x - y)*(x + y)*3` rewrites to `3*x^2 - 3*y^2`. So do `Fraction` and `Q`
(`-3/2`), `Quotient` (its representative), `Fp<P>`, `Polynomial` and
`Univariate` (highest degree first, `3*x^2*y - x + 1`). `eqn_core::print`
holds the precedence levels the printers share.
