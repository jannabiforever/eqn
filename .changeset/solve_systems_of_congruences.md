---
default: minor
---

# Systems of congruences

`eqn_poly::congruence::CongruenceSystem` states several congruences about
one integer, each to its own modulus, and reads them from text:
`"x = 2 (mod 3); x = 3 (mod 5); x = 2 (mod 7)"`. `solve_for` answers with a
`ResidueClasses`, here `{23 (mod 105)}`. The moduli need not be coprime, and
a congruence may be any polynomial one, such as `x^2 = 1 (mod 8)`.

Congruences of degree at most one are combined by the Chinese remainder
theorem without factoring their moduli, so moduli of any size work. For the
others the moduli are factored and the common roots of the whole system are
lifted prime power by prime power. A system with other symbols, or with more
roots than can reasonably be listed, comes back as a condition.

`ResidueClasses` is a set of integers given by residues to a modulus, held
by its least modulus so that equal sets compare equal, with `contains` and
`intersection`. An equation in `Z/nZ` converts into a `PolynomialCongruence`
with `From`, and moduli are no longer limited to what trial division can
factor.
