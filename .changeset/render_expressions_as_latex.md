---
default: minor
---

# Render expressions as LaTeX, or with a printer of your own

Every `ToAst` type implements `eqn_core::print::ToMath`: its syntax tree
lowers to `Math`, a neutral expression tree, by the `Role` its grammar gives
each operator, and a `Printer` writes that tree. `expr.latex()` is SymPy's
`latex(expr)`; `expr.printed_with(&printer)` uses any other printer.

- `LatexPrinter` has settings for products (side by side, `\cdot` or
  `\times`), folding reciprocals into `\frac`, and `e^{x}` for `exp`. Greek
  names become commands and `x_1` a subscript.
- A printer of your own overrides only the `Printer` methods it changes and
  hands the rest to `fallback()`, a `LatexPrinter` by default; children are
  written through the outermost printer, so an override applies at every
  depth.
