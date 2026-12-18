---
default: minor
---

# Print solutions of differential equations and recurrences

`ExponentialSolutions::functions(variable)` and `ExponentialSolutions::sequences(index)` display a basis as functions `{exp(2*x), x*exp(2*x)}` or as sequences `{2^k, k*2^k}`, with `...` for the part that is left undetermined. `FirstOrderSolution` displays an explicit solution as its value, an implicit one as `e = 0`, and `unknown` otherwise.
