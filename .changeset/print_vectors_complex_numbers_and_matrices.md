---
default: major
---

# Printing for vectors, complex numbers, blades and matrices

`Math` has a new node, `Math::Matrix`, and `Printer` a method `matrix` for it;
the LaTeX printer writes a `pmatrix`. A `match` on `Math` without a wildcard
arm needs the new case.

`Matrix` and `SquareMatrix` lower to that node, and `SquareMatrix` has
`Display`. `Complex<R>` is written `2 - 3*i`. A `Vector` whose generators can
be written is the linear combination `3*a - b`, through the new
`RingExpr::combination`. `Symbol` implements `ToAst`.

In `eqn-clifford`, a `Blade` is the product of its generators, `a*b*c`, so a
`Multivector` reads `3 - a + 2*a*b`. In `eqn-physics`, the axes are written
`e_t`, `e_x`, `e_y`, `e_z`, and a `DiracSpinor` is written as a column.
