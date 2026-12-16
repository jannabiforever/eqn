---
default: major
---

# Unevaluated integrals in elementary expressions

`ElementaryExpr` gains the node `Integral { wrt, inner }`, written `Int(f, x)`, next to `D(f, x)`. Differentiating it in its own variable gives the integrand back, and in another variable passes under the integral sign. `integrated` evaluates a rational integrand in closed form (rational part plus logarithms) and leaves the rest as `Int`; `with_integrals_evaluated` does so for every integral in an expression.

Breaking: `ElementaryExpr`, `eqn_core::print::Math` and `eqn_parser::Role` each have a new variant (`Integral`), and `Printer` has a new method `integral`, so exhaustive matches need a new arm.
