---
default: minor
---

# Integrals of rational functions print

`RationalIntegral` implements `Display` and `ToAst`: the whole antiderivative as a sum of its rational part and its logarithms, such as `1/2*x^2 - x + log(x - 1)` or `1/2*i*log(x + i) - 1/2*i*log(x - i)`.
