---
default: minor
---

# Deciding whether a real algebraic number is constructible

`SquareRootTower::construct` turns a `RealAlgebraic` into a `Constructible`
built from square roots, or returns `None` when no such expression exists, and
`RealAlgebraic::is_constructible` asks only the question. The search is
complete: a constructible number of degree `2^m` is a root of a quadratic over
an index-two subfield, whose coefficients are the sum and product of two real
conjugates. So `x^3 - 2` (doubling the cube) and `x^3 - 3*x - 1` (trisecting 60
degrees) are refused, and `2 cos(2 pi / 17)` is built in three quadratic steps.
