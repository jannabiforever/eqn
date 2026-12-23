---
default: minor
---

# Evaluate an expression at given values of its symbols

`eqn_core::evaluate::Evaluate` folds an expression to an element of its set
under an `Assignment` of elements to symbols, using the operations of the
structure it is written for: `expr.evaluate(&Assignment::from([("x", 3)]))`
is `Ok(value)`, and `evaluate_partially` returns the expression with what is
known folded. A tree that does not fold, because a symbol has no value or a
node has none in the set, comes back as `Unevaluated`, which names the
unassigned symbols. It is implemented for `MonoidExpr`, `GroupExpr`,
`SemiRingExpr`, `RingExpr`, `LatticeExpr` (complements stay symbolic) and
`ElementaryExpr`, where `exp`, `log`, `sin` and `cos` are folded at their
trivial points only and the variable of a derivative or integral is not
replaced.
