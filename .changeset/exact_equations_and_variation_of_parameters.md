---
default: minor
---

# Exact equations and variation of parameters

`eqn_analysis::first_order::PfaffianEquation` is the equation `M dx + N dy = 0`. `is_exact` tests whether the form is closed, `potential` finds a function `F` with `F_x = M` and `F_y = N`, and `solution` returns the level curves `F - C = 0`, or what `FirstOrderEquation::solution` finds for `y' = -M / N` when the equation is not exact. `FirstOrderEquation::solution` in turn tries the exact form of a slope written as a quotient, last.

`eqn_analysis::linear::LinearEquation` is the equation `a_0 y + a_1 y' + ... + a_n y^(n) = g` of any order. Given a fundamental system of the homogeneous equation, `particular_solution` finds a solution by variation of parameters and `general_solution` adds the arbitrary constants; `ElementaryExpr::wronskian` is the determinant both use.

`ElementaryExpr::integrated` goes further, which both solvers lean on: it is linear (a sum is integrated term by term and factors free of the variable come out), and it integrates the sine and the cosine of `a x + b` and a polynomial times exponentials of such arguments. `x y` integrates in `x` to `1/2*x^2*y`, and `x exp(x)` to `x*exp(x) - exp(x)`, where both stayed `Int(..., x)` before.
