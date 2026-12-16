---
default: minor
---

# Solve polynomial systems over a field

`eqn_poly::polynomial_system::PolynomialSystemSolver<F>` solves a system of polynomial equations in several unknowns for the points with coordinates in `F`. It takes a lexicographic Groebner basis, finds the roots of the polynomial in one variable, substitutes each and repeats. Unknowns a branch leaves unconstrained become parameters; other infinite solution sets, and systems with other symbols in the coefficients, come back as a condition.
