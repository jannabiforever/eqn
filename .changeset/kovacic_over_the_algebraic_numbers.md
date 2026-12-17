---
default: minor
---

# Kovacic's first case over the algebraic numbers

`OrePolynomial::algebraic_liouvillian_solution` runs the first case of Kovacic's algorithm with algebraic constants, so irrational exponents, rates and poles no longer leave the search undecided: `y'' = y / x^2` gets `x^{(1 + \sqrt{5}) / 2}` and `y'' = -y` gets `e^{i x}`. `LiouvillianSolution<K>` is now generic over the field of constants `K`, a `LiouvillianConstants`; `liouvillian_solution` still searches over the rationals.
