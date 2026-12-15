---
default: minor
---

# Build expressions with operators, and query their symbols

`SemiRingExpr` implements `+` and `*`, `RingExpr` also `-` and unary `-`,
and `ElementaryExpr` also `/`; each builds the same flat tree the parser
reads. They gain `constant(value)` and `pow(n)`, whose zeroth power is one.
`Expression` gains provided methods: `symbols(["x", "y"])` makes symbol
expressions, `free_symbols()` returns the set of symbols that occur
(`degrees_of_freedom` is its size), `contains_symbol(&s)`, and `size()`
counts the nodes of the tree.
