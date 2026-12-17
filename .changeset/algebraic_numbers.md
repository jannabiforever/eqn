---
default: minor
---

# Algebraic numbers

`eqn_poly::algebraic` adds `Algebraic`, a complex algebraic number `a + b i` with real algebraic parts, and the field `AlgebraicNumbers`, the algebraic closure of the rationals. `Algebraic::roots_of` lists every complex root of a polynomial over the rationals: the real and imaginary parts come from two resultants, and the pairs that are roots are told apart by interval arithmetic.
