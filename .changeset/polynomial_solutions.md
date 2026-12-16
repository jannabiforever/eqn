---
default: minor
---

# Polynomial solutions of linear differential equations and recurrences

`OrePolynomial::polynomial_solutions` in `eqn_poly::polynomial_solutions` returns a basis of the polynomial solutions of `L y = 0` for a differential or recurrence operator `L` with coefficients in `Q(x)`. The degree of a solution is bounded by the largest natural root of the indicial polynomial at infinity, and the coefficients come from the kernel of a matrix, so an empty basis proves that zero is the only polynomial solution.

`eqn_algebra::matrix::Matrix` over a field gains `reduce_rows` (reduced row echelon form) and `kernel`.
