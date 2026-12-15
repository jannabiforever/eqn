---
default: minor
---

# Render expressions as LaTeX, or with a printer of your own

Every expression type, `Equation`, the number sets and the polynomials
implement `eqn_core::print::ToMath`: they lower to `Math`, a neutral
expression tree, and a `Printer` writes that tree. `expr.latex()` is
SymPy's `latex(expr)`; `expr.printed_with(&printer)` uses any other printer.

- `LatexPrinter` has settings for products (side by side, `\cdot` or
  `\times`), folding reciprocals into `\frac`, and `e^{x}` for `exp`. Greek
  names become commands and `x_1` a subscript.
- `Plain` is the text the parsers read, which `Display` writes.
- A printer of your own overrides only the `Printer` methods it changes and
  hands the rest to `fallback()`, for instance a wrapped `LatexPrinter`;
  children are written through the outermost printer, so an override applies
  at every depth.
