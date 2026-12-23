---
default: minor
---

# Non-panicking variants of the value preconditions

Each function that panicked on a bad value has a `checked_*` counterpart that
returns `None` instead, and the panicking one is that counterpart plus
`expect`: `Fp::checked_inverse`, `Fraction::checked_new`,
`UniqueFactorizationDomain::checked_factor` (zero has no factorization),
`Algebraic::checked_reciprocal`, `RealAlgebraic::checked_reciprocal`,
`Permutation::checked_new`, `Permutation::checked_from_cycles`,
`PowerSet::checked_new`, `Matrix::checked_from_rows`, `Matrix::checked_add`,
`Matrix::checked_mul`, `Matrix::checked_augment`,
`PolynomialCongruence::checked_new` and `ResidueClasses::checked_new`.
