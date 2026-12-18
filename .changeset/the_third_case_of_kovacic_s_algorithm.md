---
default: minor
---

# The third case of Kovacic's algorithm

`OrePolynomial::liouvillian_solution` and `algebraic_liouvillian_solution` now run all three cases of Kovacic's algorithm. A new variant `LiouvillianSolution::Algebraic(m)` carries the minimal polynomial `m` of `y' / y` over the rational functions, of degree 4, 6 or 12, so `exp ∫ ω` solves the equation for every root `ω` of `m`. These are the equations whose Galois group is the tetrahedral, octahedral or icosahedral group, such as `y'' = r y` with exponent differences `1/2, 1/3, 1/3` at the three singular points. Over the algebraic numbers the answer is never `Undecided`: an equation is `Nonexistent` exactly when none of the cases has a solution. `LiouvillianSolution` prints `m` as `y'/y = w where m = 0`.

`GcdDomain::gcd` for a Euclidean domain normalizes every remainder, which keeps the coefficients of the intermediate remainders small.
