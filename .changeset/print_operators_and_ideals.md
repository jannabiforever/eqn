---
default: minor
---

# Print operators, differential polynomials and ideals

`OrePolynomial` displays as `x*D^2 + (x + 1)*D - 1`, with the indeterminate named by the new `SkewDerivation::SYMBOL` (`D` for differentiation, `S` for the shift). `DifferentialPolynomial` displays as a polynomial in `y`, `y_1`, `y_2`; `PolynomialIdeal` as its reduced basis `<x^2 - y, x*y - 1>`; `RegularDifferentialSystem` as `{y_1^2 - 4*y = 0; 2*y_1 != 0}` and `RadicalDifferentialIdeal` as its components joined by `or`.
