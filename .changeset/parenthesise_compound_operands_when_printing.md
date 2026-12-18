---
default: patch
---

# Parenthesise compound operands when printing

A coefficient that displays as a sum is now one operand of the expression around it: a polynomial over the algebraic numbers prints `(1 + i)*x` where it printed `1 + i*x`. A fraction puts a numerator or a denominator written with operators in parentheses: `(x + 1)/x^2`, `x/(x - 1)` and `(1/2)/x` where it printed `x + 1/x^2`, `x/x - 1` and `1/2/x`. Rationals, integers and every other single-token value print as before.
