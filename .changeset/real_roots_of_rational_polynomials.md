---
default: minor
---

# Counting and isolating the real roots of a rational polynomial

`Univariate<Q>` gains `real_root_count`, `real_root_count_in`,
`isolating_intervals`, `root_bound` and `narrowed`, each with a `checked_*`
counterpart that returns `None` for the zero polynomial. Roots are counted
once and the intervals are exact: each holds exactly one root and has no root
as an end. `RealAlgebraic::enclosed_within` returns the interval that
`approximation` returns as a pair, and the two private interval types of
`eqn-poly` are gone in favor of `eqn_algebra::interval::Interval`.
