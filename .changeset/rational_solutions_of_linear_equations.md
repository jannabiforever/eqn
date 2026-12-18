---
default: minor
---

# Rational solutions of linear differential equations and recurrences

`OrePolynomial::rational_solutions` gives a basis of the rational solutions of a linear differential equation or recurrence with rational-function coefficients over the rationals, and proves there are none when the basis is empty. `OrePolynomial::universal_denominator` is the polynomial behind it, which the denominator of every rational solution divides: from the indicial polynomials at the singularities for a differential equation, and by Abramov's algorithm for a recurrence. So `x^2 y'' + 4 x y' + 2 y = 0` gets `1/x` and `1/x^2`, and `(n + 2) u(n + 1) = n u(n)` gets `1/(n^2 + n)`.
