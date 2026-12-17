---
default: minor
---

# Print solution sets

`SolutionSet` and `SystemSolutionSet` implement `Display` in ASCII set notation built from the `Display` of their expressions: `{2, -2}`, `{}`, `all` and `{x^2 = 4}` for one unknown; `{(2, 1)}`, `{(3 + -1*t1, t1) : t1}`, `{(1, 2)} or {(3, 4)}` and `{x*y = 1; x + y = 2}` for systems.
