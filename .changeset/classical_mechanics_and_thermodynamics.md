---
default: minor
---

# Classical mechanics and thermodynamics in `eqn-physics`

`eqn_physics::mechanics` works over any differential ring of functions.
`PhaseSpace` has the Poisson bracket, Hamilton's equations, the flow series of
iterated brackets, and tests for conserved quantities and canonical
coordinates. `ConfigurationSpace` has the generalized momenta, the energy
function, the total time derivative, the Euler-Lagrange expressions, the mass
matrix, the variation and Noether charge of an infinitesimal transformation,
and, over a differential field, the Legendre transform of a Lagrangian that is
quadratic in the velocities.

`eqn_physics::thermodynamics` writes a partial derivative at a fixed third
quantity as a quotient of Jacobians: `StateSpace::partial(x, y, z)` is
`(\partial x / \partial y)_z`. `SimpleSystem` starts from the internal energy
`U(S, V)` and gives temperature, pressure, the three other potentials, the heat
capacities, the thermal expansion coefficient and the compressibilities.
