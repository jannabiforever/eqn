---
default: minor
---

# Equations with one unknown in a free group

`eqn_algebra::group::free` adds the free group `FreeGroup` (words with `a^-1` for inverses, a `Group` through `FreeGroupMul`) with cyclic reduction, primitive roots, `nth_root` and the conjugators `x a x^-1 = b` as a `FreeGroupFamily`, and `FreeGroupEquation`, which states an equation such as `X a X^-1 = b` and solves it for one letter.

`solve_for` describes the solutions exactly, as words and families `u v^k w` for every integer `k`, when the unknown occurs at most twice after free reduction (conjugacy and square roots), and for identities. A higher degree gives an `Undecided` set holding the solutions found by search up to a stated length; `solutions_up_to` runs that search for any length.
