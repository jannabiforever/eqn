---
default: minor
---

# Min-plus and two-sided linear systems

`eqn_algebra::tropical` adds the completed min-plus semiring `MinPlus` on `ExtendedInteger`, so `Matrix::greatest_solution` also solves `A x = b` there, and `-x` on an extended integer carries one semiring onto the other. Over both, `Matrix::greatest_two_sided_solution` gives the greatest `x` below a bound with `A x = B x`, and `Matrix::two_sided_solution` a solution other than the zero vector when there is one. The new marker `DiscreteTropicalSemiRing` states what the two-sided method needs.
