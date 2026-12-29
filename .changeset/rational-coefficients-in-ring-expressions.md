---
default: minor
---

# Rational coefficients in ring expressions

A ring expression over the rationals reads `1/2*x + 1` and `(1/2)*x`: `/` is
read between two numerals as one constant, so a polynomial with rational
coefficients prints back as it was read. `x/2` stays an error, since a ring has
no inverses.
