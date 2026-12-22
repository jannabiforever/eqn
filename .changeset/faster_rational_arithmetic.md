---
default: patch
---

# Faster rational arithmetic

Reducing a rational to lowest terms no longer computes quotients the gcd throws away or multiplies by a unit that is one, which halves the allocations of a product of rational polynomials. `EuclideanDomain` gains `remainder` and `quotient`, defaulting to the components of `div_rem`, and the integers implement them and `normalize` directly.
