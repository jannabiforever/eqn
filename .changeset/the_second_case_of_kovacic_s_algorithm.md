---
default: minor
---

# The second case of Kovacic's algorithm

`OrePolynomial::liouvillian_solution` and `algebraic_liouvillian_solution` now also run the second case of Kovacic's algorithm. A new variant `LiouvillianSolution::Quadratic { rational: a, radicand: b }` says that both `y = exp ∫ (a ± sqrt(b))` solve the equation, so `y' / y` is algebraic of degree two over the rational functions. Equations whose pole orders leave only the second case open are now decided: `y'' = y / x^3` is `Nonexistent` instead of `Undecided`, and `y'' = y / x^2` over the rationals gives `a = 1/(2x)`, `b = 5/(4x^2)`.
