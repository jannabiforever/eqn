---
default: major
---

# `DefiningPolynomial` is monic of degree `N` by construction

`DefiningPolynomial::coefficients() -> Vec<Fp<P>>` is replaced by
`DefiningPolynomial::lower_coefficients() -> [Fp<P>; N]`, the `N`
coefficients below the leading `1`. An implementor can no longer return a
polynomial of the wrong degree or one that is not monic, so
`Modulus::polynomial` no longer panics.

To migrate an implementation, drop the trailing `1` and return an array:
`[1, 0, 1].map(Fp::new).to_vec()` becomes `[1, 0].map(Fp::new)`.
