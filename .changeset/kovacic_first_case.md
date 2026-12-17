---
default: minor
---

# Kovacic's algorithm, first case

`OrePolynomial::liouvillian_solution` in `eqn_poly::kovacic` looks for a solution `y` of a second-order linear differential equation over `Q(x)` whose logarithmic derivative `y' / y` is a rational function. The result is a `LiouvillianSolution`: `Exponential(u)` with `y = exp(int u)`, `Nonexistent` when the orders of the poles rule out every case of Kovacic's theorem (the Airy equation, for one), or `Undecided` when the second or third case is still possible or the search needs irrational numbers.

`ElementaryExpr::exponential_of_integral` in `eqn_analysis::integral` writes `exp(int u)` as an expression.
