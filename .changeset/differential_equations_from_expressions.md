---
default: minor
---

# Differential equations written as expressions

`eqn_analysis::differential_equation::DifferentialEquation` reads an ordinary differential equation such as `D(D(y, x), x) - 3 D(y, x) + 2 y = 0`, taking the unknown and the variable from its derivatives, and `solution` hands it to the solver for its class: first-order equations to `FirstOrderEquation`, linear homogeneous equations with constant coefficients to the characteristic polynomial (complex roots with rational parts give `cos` and `sin`), and other linear homogeneous equations over the rational functions to the polynomial solutions and Kovacic's algorithm. The answer is a `DifferentialSolution` with fresh constants `C1, C2, ...`: `General`, `Partial` when only some solutions are found, `Implicit`, or `Unknown`. It prints as `{C1*exp(x) + C2*exp(2*x) : C1, C2}`. `order`, `linear_coefficients`, `operator` and `first_order` expose the classification.
