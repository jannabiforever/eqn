---
default: major
---

# Power sets, and LaTeX for joins and meets

`eqn_algebra::lattice::power_set` adds `PowerSet<N>`, the subsets of `{0, ..., N - 1}`, with the operators `PowerSetUnion<N>` and `PowerSetIntersection<N>`. Their pair `PowerSetAlgebra<N>` is a Boolean algebra, so `BooleanRewriter` and `BooleanSolver` work over it. A subset is written `{0, 2}`, also as a constant of a lattice expression: `"x & {0, 2} | ~y".parse()`. For this the parser reads text in balanced braces as one literal.

Lattice expressions print as LaTeX with `\vee`, `\wedge` and `\neg`, or with `\cup`, `\cap` and `^{c}` when `LatexPrinter::joins_as_unions` is set. A meet under a join is parenthesized, and a join under a meet.

Breaking: `Role` gains `Join`, `Meet` and `Complement`, `Math` gains nodes of the same names (written by `Printer::join`, `meet` and `complement`), and `LatexPrinter` gains the field `joins_as_unions`. An exhaustive `match` on either enum needs the new arms, and a `LatexPrinter` literal needs the field or `..LatexPrinter::DEFAULT`. The complement of a constant now prints as `~0`, not `~(0)`.
