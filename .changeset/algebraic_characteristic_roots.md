---
default: minor
---

# Complete solutions of equations with constant coefficients

`OrePolynomial::algebraic_exponential_solutions` solves a linear differential equation or recurrence with constant rational coefficients over the algebraic numbers: every complex root of the characteristic polynomial becomes a rate, so `y'' + y = 0` gets `e^{ix}` and `e^{-ix}` and the Fibonacci recurrence gets the golden ratio. For a differential equation the basis is always complete.
