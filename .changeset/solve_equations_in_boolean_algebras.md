---
default: minor
---

# Solve equations in Boolean algebras

`eqn_algebra::lattice::solver::BooleanSolver` solves a system of equations between `LatticeExpr`s over a Boolean algebra for several unknowns by Boole's successive elimination. The answer is the reproductive general solution as a parametric family, empty when the system is contradictory, and a condition when solvability depends on the other symbols.
