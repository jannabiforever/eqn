---
default: minor
---

# Bernoulli and homogeneous first-order equations

`FirstOrderEquation::solution` now also solves Bernoulli equations `y' = b y + a y^n` through `v = y^{1 - n}` and homogeneous equations `y' = \varphi(y / x)` through `u = y / x`, both as implicit relations. `bernoulli_coefficients` and `homogeneous_profile` expose the classification.
