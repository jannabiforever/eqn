---
default: minor
---

# Integers modulo n, and polynomial congruences

`eqn_algebra::number` gains the ideal `IntegerMultiples<M>` (`nZ`), the set
`Zn<M>` of residue classes and the ring `IntegersModulo<M>`, built as the
quotient of the integers like every other quotient ring; a modulus of zero
fails to compile.

`eqn_poly::congruence::CongruenceSolver<M>` solves polynomial equations in
one unknown in `Z/nZ`: `"x^2 = 4"` modulo 77 has the four roots 2, 9, 68
and 75. It finds the roots modulo each prime dividing `n`, lifts them to
prime powers by Hensel's lemma and combines them by the Chinese remainder
theorem. Coefficients that depend on other symbols, or more roots than can
reasonably be listed, come back as a condition.
