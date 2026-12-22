---
default: patch
---

# Faster integer gcd

The integers divide with a single division instead of two, and take their gcd from `num-integer` instead of the Euclidean loop, which allocated a new integer at every step. `EuclideanDomain` gains `euclidean_gcd`, defaulting to the Euclidean algorithm, so other Euclidean domains are unchanged. Factoring a degree 18 product over the integers is about six times faster.
