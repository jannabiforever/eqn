---
default: minor
---

# Constructible numbers in a tower of square roots

`eqn_poly::constructible` holds the numbers reached from the rationals by field
operations and square roots as elements of a `SquareRootTower`: each root is
adjoined only when the field lacks it, so `sqrt(2)*sqrt(3)` and `sqrt(6)` are the
same element and `sqrt(3 + 2*sqrt(2))` is `1 + sqrt(2)`. Sums, products,
reciprocals, signs and square roots cost a few rational operations per level
instead of a resultant and a factorization, and `RealAlgebraic::from(&number)`
converts back.
