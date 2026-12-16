---
default: minor
---

# Systems of equations and matrices

`eqn_core::solver` gains `System<E>`, a list of equations that parses from
`x + y = 3; x - y = a` (or one equation per line) and prints back the same
way; `SystemSolver`, the counterpart of `Solver` for several unknowns; and
`SystemSolutionSet<E>`, whose `Family` gives each unknown as an expression
in parameters that range over the domain, so one solution, a line of
solutions and a lattice of solutions are all written the same way.
`System::fresh_parameters` names those parameters without clashing with the
system's symbols.

`eqn_algebra::matrix::Matrix<R>` is the matrices over a ring, with sum,
product, transpose, block augmentation and the elementary row operations.
