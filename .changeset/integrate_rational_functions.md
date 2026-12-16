---
default: minor
---

# Integrate rational functions

`eqn_poly::integration::RationalIntegral::of` integrates a rational function over the rationals: the polynomial part termwise, the rational part by Hermite reduction, and every logarithm whose coefficient is a rational number, from the partial fractions over the irreducible factors of the square-free denominator. The result is `rational + \sum c_i \log v_i + \int remainder`; the remainder is zero exactly when no logarithm needs an irrational coefficient, and `derivative` gives back the integrand.
