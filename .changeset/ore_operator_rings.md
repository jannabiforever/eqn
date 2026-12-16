---
default: minor
---

# Ore polynomial rings for linear differential and recurrence operators

`eqn_poly::ore` adds `OrePolynomial<S>`, the elements of the Ore polynomial ring `K[\partial; \sigma, \delta]` in which `\partial a = \sigma(a) \partial + \delta(a)`. `Differentiation<K>` gives the linear differential operators over a differential field and `Shift<F>` the linear recurrence operators over `F(n)`, from the same code. Operators compose, act on the coefficient field, and have right Euclidean division, `gcrd` and `lclm`.
