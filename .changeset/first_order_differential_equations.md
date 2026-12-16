---
default: minor
---

# First-order differential equations

`eqn_analysis::first_order::FirstOrderEquation` states `y' = f(x, y)` and `solution` gives its general solution with one arbitrary constant: explicit for a linear equation (integrating factor), implicit for a separable one. Integrals of rational functions are evaluated and the others stay as `Int`.
