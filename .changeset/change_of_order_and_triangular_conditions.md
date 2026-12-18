---
default: minor
---

# Change of monomial order and triangular conditions for polynomial systems

`PolynomialIdeal::in_order` holds the same ideal by its reduced Groebner basis in another monomial order. When the ideal has finitely many zeros it converts the basis by the linear algebra of Faugere, Gianni, Lazard and Mora (FGLM) instead of running Buchberger's algorithm again. `PolynomialIdeal::standard_monomials` lists the monomials that are no leading monomial of the ideal, a basis of the quotient algebra, when they are finitely many.

`PolynomialSystemSolver` now computes a degree reverse lexicographic basis and changes its order, which is much faster on systems with finitely many solutions. A branch with infinitely many solutions that are not a parametric family comes back as a condition holding its reduced lexicographic basis, beside the branches that were solved, where the whole input used to come back unchanged.
