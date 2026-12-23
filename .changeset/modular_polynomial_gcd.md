---
default: minor
---

# Modular gcd of polynomials over the integers and rationals

The gcd of polynomials in one symbol over `Z` is found by reduction modulo
word-sized primes and the Chinese remainder theorem, and over `Q` through the
primitive integer polynomials (Gauss's lemma). Degree-60 integer gcds take
about 1 ms instead of 70 ms, and degree-30 rational gcds 0.3 ms instead of
300 ms. New defaulted hooks `GcdDomain::polynomial_gcd`,
`EuclideanDomain::fast_polynomial_gcd` and `PerfectField::univariate_gcd` let
a domain supply its own algorithm; the square-free decomposition over `Q` uses
it. Polynomials in several symbols still use the subresultant algorithm.
