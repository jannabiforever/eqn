---
default: minor
---

# Euler-Cauchy equations, systems, right-hand sides and initial values

Four additions to `eqn_poly::constant_coefficients`:

- `OrePolynomial::euler_cauchy_form` writes an Euler-Cauchy operator as `x^s P(x d/dx)` and returns the weight `s` with the constant-coefficient operator `P`, whose exponential solutions `ExponentialSolutions::powers(variable)` displays as `{x^2, x^2*log(x)}`.
- `inhomogeneous::ExponentialPolynomial` is a sum of `p(x) e^(r x)`, also read as the sequence of `p(k) r^k`. `OrePolynomial::particular_solution` solves `L y = f` for such an `f` by undetermined coefficients, for differential equations and for recurrences, resonant rates included.
- `ExponentialSolutions::function_with_initial_values` and `sequence_with_initial_values` give the solution with `y(0), y'(0), ...` or `u(0), u(1), ...` prescribed, over the algebraic numbers as well.
- `system::ExponentialVectorSolutions::of` solves `y' = A y` for a constant matrix from its generalized eigenvectors, `of_rational` with every complex eigenvalue as an algebraic number, and `Univariate::characteristic_of` is the characteristic polynomial of a matrix.

`ElementaryExpr::exponential_polynomial` in `eqn-analysis` turns an exponential polynomial into an expression.
