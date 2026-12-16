---
default: minor
---

# Monomial orders and Groebner bases

`eqn_poly::groebner` adds the `MonomialOrder` trait with the `Lex` and `DegRevLex` orders, and `PolynomialIdeal<F, O>`: an ideal of a polynomial ring over a field, held by its reduced Groebner basis (Buchberger's algorithm with the product and chain criteria). It reduces a polynomial to its normal form modulo the ideal and decides ideal membership.
