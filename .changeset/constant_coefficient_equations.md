---
default: minor
---

# Linear differential equations and recurrences with constant coefficients

`eqn_poly::constant_coefficients` solves `L y = 0` for an Ore operator `L` with constant coefficients from the roots of its characteristic polynomial. `OrePolynomial::characteristic` gives that polynomial, and `exponential_solutions` the basis `x^j e^{r x}` for a differential operator or `k^j r^k` for a recurrence operator, as `ExponentialMonomial`s with the order of the equation, so a basis shorter than the order says that roots lie outside the field. `ElementaryExpr::exponential_monomial` in `eqn-analysis` turns a monomial into the function it stands for.

`eqn-analysis` now depends on `eqn-poly`.
