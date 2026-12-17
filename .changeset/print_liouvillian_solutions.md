---
default: minor
---

# Print Liouvillian solutions

`LiouvillianSolution` implements `Display` as the logarithmic derivative that Kovacic's algorithm found: `y'/y = 2/x`, `y'/y = 1/(4*x) +- sqrt(1/x)`, `none` and `undecided`. Coefficients over the algebraic numbers print in their own notation, as in `y'/y = (1/2 + 1/2*sqrt(3)*i)/x`.
