---
default: minor
---

# Real algebraic numbers

`eqn_poly::real_algebraic` adds `RealAlgebraic`, a real root of a polynomial over the rationals, held by its minimal polynomial and its place among the real roots, so equal numbers are equal values. `RealAlgebraicNumbers` is the field: sums and products come from resultants, and the right root is picked by refining isolating intervals from Sturm sequences. The numbers are ordered (`Ord`, `sign`), `RealAlgebraic::roots_of` lists the real roots of a polynomial, and `approximation` gives a rational interval of any width.
