---
default: minor
---

# Straightedge-and-compass steps for a constructible number

`RulerAndCompass::constructing` turns a constructible number into the steps
that draw it as the point `(t, 0)` from the origin and the unit point: lines,
circles and the points where they meet. Sums are reflections in a midpoint,
products and quotients are similar triangles on the `y` axis, and square roots
are the height of a right triangle on a diameter. Every step is checked exactly
while the list is built, and `points` replays it. The heptadecagon cosine takes
325 steps. `Constructible::as_quadratic` exposes a number as `base +
coefficient * sqrt(radicand)`, and `Sub` is implemented for `Constructible`.
