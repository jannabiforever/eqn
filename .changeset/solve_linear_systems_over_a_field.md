---
default: minor
---

# Solve linear systems over a field

`eqn_poly::linear_system::LinearSystemSolver<F>` solves systems of
equations of degree at most one in the unknowns over any field, by
Gauss-Jordan elimination: `"x + y = 3; x - y = 1"` has the one solution
`(2, 1)`, an underdetermined system is a family with one parameter per
free unknown, and contradictory equations have none. Right-hand sides may
contain other symbols; a system whose consistency depends on them, or that
is not linear with constant coefficients, comes back as a condition.
