---
default: minor
---

# Print expressions with `Display`, through the grammar that parses them

Every expression type (`MonoidExpr`, `GroupExpr`, `SemiRingExpr`, `RingExpr`,
`ElementaryExpr`, `DifferentialForm`), `Equation`, `Polynomial` and
`Univariate` implement `eqn_parser::ToAst`, the counterpart of `FromAst`, and
`Display` writes that tree with `Grammar::unparse`: the inverse of the
parser, which adds only the parentheses the grammar needs. The printed text
parses back to the same tree, so `x*(-3)` stays a product with a constant and
`(x - y)*(x + y)*3` rewrites to `3*x^2 + -3*y^2`. Polynomials write a
negative coefficient as a subtraction (`3*x^2*y - x + 1`). `Fraction`, `Q`,
`Quotient` and `Fp<P>` display as their literals (`-3/2`).

A grammar can now declare what its operators mean with
`Grammar::role(symbol, Role::Sum)` and friends, which other notations read.
