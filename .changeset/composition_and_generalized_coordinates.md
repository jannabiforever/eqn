---
default: minor
---

# Composition of functions and generalized coordinates

`eqn_algebra::differential` gains `Composition`, a differential ring of
functions closed under simultaneous substitution for its variables, and
`RationalComposition` for substituting fractions. `PolynomialRing<R>`
composes always, and `FractionField<R>` composes where the denominator
does not vanish.

`eqn-physics` uses it for point transformations:
`ConfigurationSpace::in_coordinates` writes a Lagrangian in new
generalized coordinates, with velocities and accelerations following
from the total time derivative, and `point_transformation` gives the
substitution itself. `LegendreTransform` implements `Display`.
