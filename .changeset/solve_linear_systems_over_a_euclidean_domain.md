---
default: minor
---

# Solve linear systems over a Euclidean domain

`eqn_poly::linear_system::EuclideanLinearSystemSolver<R>` solves linear
systems over any Euclidean domain, such as linear Diophantine systems over
`Z`: `"2*x + 3*y = 1"` is the family `(-1 + 3*t1, 1 - 2*t1)` up to the
choice of generator, and `"2*x + 4*y = 1"` has no solution. A system whose
solvability depends on other symbols (`2*x = a`) comes back as a condition.

`Matrix::echelon_rows` brings a matrix over a Euclidean domain to row
echelon form by row operations that are invertible over the domain.
