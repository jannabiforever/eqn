---
default: minor
---

# Render expressions as LaTeX

`eqn_core::print::Latex`, the counterpart of SymPy's `latex(expr)`:
`expr.latex().to_string()` gives math-mode source. It is implemented for
the integers, `Symbol` (`theta_1` is `\theta_{1}`), `Fraction` and `Q`
(`-\frac{3}{2}`), `Fp<P>`, `Quotient`, `Equation`, every expression type,
`Polynomial` and `Univariate`. Products are juxtaposed (`2 x y`), powers are
superscripts, negative powers of an `ElementaryExpr` go under a fraction bar,
and differential forms use `\wedge`.
