---
default: minor
---

# Locate real roots by certified intervals

`eqn_analysis::numeric` (experimental): `Isolating<B>`, an estimate proved to
hold exactly one solution, `Located<E, B>`, the solutions of an equation in a
window as isolated and undecided regions, and the `Locator` trait.
`RationalPolynomialLocator` locates the real roots of a polynomial equation
over the rationals to within a given error: rational roots exactly, irrational
ones in intervals, and it says whether every root lies in the window. A
located set that is exact reads off as a `SolutionSet` with
`Located::into_solution_set`.
