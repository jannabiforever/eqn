---
default: minor
---

# Every rational function over the rationals has a closed integral

`RationalIntegral::algebraic_logarithms` integrates what `remainder` leaves: the terms `c log(x - a)` over the complex roots `a` of its denominator, with the residue `c` as an algebraic number. So `1 / (x^2 + 1)` integrates to `-i/2 log(x - i) + i/2 log(x + i)`.
