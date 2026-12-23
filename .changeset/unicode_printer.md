---
default: minor
---

# Unicode pretty printer

`expr.unicode().to_string()` writes an expression as Unicode text, the way
`expr.latex()` writes LaTeX: `x^2` as `x²`, products with `·`, Greek names as
letters, `x1` as `x₁`, `∧` for forms, `√x` for the power 1/2, and a slash for
fractions. `UnicodePrinter` in `eqn_core::print::unicode` configures fraction
folding and unions in place of joins.
