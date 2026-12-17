---
default: minor
---

# Algebraic numbers print

`RealAlgebraic` and `Algebraic` implement `Display` and `ToAst`: a rational prints as its literal, a number of degree two with a square root (`1/2 + 1/2*sqrt(5)`), any other real number as `RootOf(x^3 - 2, 0)`, the real root of that index of its minimal polynomial, and a complex number as `a + b*i`.
