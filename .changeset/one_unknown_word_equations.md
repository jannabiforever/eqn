---
default: minor
---

# One-unknown word equations

`eqn_algebra::monoid::word::WordEquation` states an equation between two words of a free monoid, such as `aXbX = Xc`, and `solve_for` describes all words for the unknown letter exactly as a `WordSolutionSet`: every word, or finitely many words plus periodic families `p^k t` for `k >= k_0`.
