---
default: minor
---

# Laurent series and expansions of elementary functions

`eqn_algebra::series::Series<R>` is a Laurent series over a commutative ring
known up to a term `O(x^N)`, with sums, products, powers, the derivative,
composition, and over a field the inverse and the quotient. The order is
tracked through every operation, so a result states exactly the terms its
operands determine.

`ElementaryExpr::series` in `eqn-analysis` expands an expression over the
rationals about a rational point: `exp`, `sin`, `cos` and `log` are composed
with the expansion of their argument, poles are kept as negative exponents,
and `SeriesError` says why an expansion does not exist as a Laurent series
with rational coefficients. `ElementaryExpr::from_series` turns the known
terms back into an expression.
