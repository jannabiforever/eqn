---
default: minor
---

# Hash, and display for factorizations and decompositions

`Matrix`, `Fraction`, `Univariate`, `Polynomial`, `Monomial` and `Power` implement
`Hash` where their entries do. `Factorization` displays as its unit and factors
as a product, and `HermiteDecomposition` and `SmithDecomposition` display their
normal form with the transforms.
