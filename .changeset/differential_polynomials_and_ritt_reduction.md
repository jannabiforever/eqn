---
default: minor
---

# Differential polynomials and Ritt's reduction

`eqn_poly::differential` adds the ring `R{y_1, ..., y_n}` of ordinary differential polynomials over constants: `DifferentialPolynomial` (a polynomial whose symbols `y`, `y_1`, `y_2`, ... are read as the derivatives of `y`), `DifferentialPolynomialRing` as a `DifferentialRing`, the rankings `Orderly` and `Eliminating`, and leaders, initials and separants.

`DifferentialPolynomial::reduce` is Ritt's reduction by a list of differential polynomials. It returns the remainder with the multiplier and the combination that certify it: `multiplier * p = remainder + sum of c_j * a_{i_j}^{(k_j)}`.
