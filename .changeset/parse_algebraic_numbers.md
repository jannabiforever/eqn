---
default: minor
---

# Algebraic numbers parse

`RealAlgebraic` and `Algebraic` implement `FromStr` and `FromAst`, so what `Display` prints reads back to the same number: `"1/2 + 1/2*sqrt(5)".parse::<RealAlgebraic>()`, `"RootOf(x^3 - 2, 0)"`, `"-1/2 + 1/2*sqrt(3)*i".parse::<Algebraic>()`. The text is read as arithmetic, with `+`, `-`, `*`, `/` and integer powers, so `(1 + sqrt(5))/2` and `sqrt(2) + sqrt(3)` work too. `sqrt` takes any number (the principal root over the complex numbers, and only nonnegative numbers over the reals), and `RootOf(f, k)` takes any nonzero polynomial `f` in `x`: `k` counts its distinct real roots from zero in increasing order. What is not a number, such as `1/0`, is an error, not a panic.
