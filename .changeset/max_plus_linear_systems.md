---
default: minor
---

# Linear systems over the max-plus semiring

`eqn_algebra::tropical` adds `ResiduatedSemiRing` (a commutative idempotent semiring with residuals `a \ b`), the completed max-plus semiring `MaxPlus` on `ExtendedInteger`, and on `Matrix` over such a semiring `apply`, `residual` (the principal solution, the greatest `x` with `A x <= b`) and `greatest_solution` of `A x = b`. `Matrix<R>` now needs only a `SemiRing`.
