---
default: minor
---

# Ordered fields, intervals, distances and estimates

`OrderedField` (a sign on a field, implemented for the rationals),
`Interval<F>` (closed intervals with exact sum, negative and product),
`Distance` and `Metric` with the `Absolute<F>` distance, `OrderedMonoid` and
`AdditiveMonoid<S>`, and the `Estimate` trait: a region of a metric space
given by a center and a bound on the distance from it. `Interval<F>` is an
`Estimate` under `Absolute<F>`.
