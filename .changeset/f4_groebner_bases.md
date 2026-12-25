---
default: patch
---

# Groebner bases by F4

`PolynomialIdeal::generated_by` completes its generators by Faugere's F4:
the S-polynomials of a step are reduced together as the rows of a sparse
matrix, with the pair criteria of Gebauer and Moeller. The basis returned is
the same reduced basis as before. In the degree reverse lexicographic order
cyclic-5 over `Q` takes 10 ms instead of 340 ms and cyclic-6 over `Q` 45 s
instead of 180 s; over a prime field cyclic-6 takes 16 ms instead of 83 s. In
the lexicographic order the gain is about threefold.
