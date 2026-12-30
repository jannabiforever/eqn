# geometry

A dynamic geometry board on [gpui](https://gpui.rs), built on eqn. Points,
lines, circles, the points where they meet, and dragging. It is a prototype
outside the published crates: its own workspace, its own lockfile, no
version, never published.

Tools: Move, Point, Segment, Line, Circle, Midpoint, Perpendicular,
Parallel, Bisector (perpendicular bisector), Polygon, Intersect, and Undo.
Segments have an exact length and polygons an exact area; a segment meets
other objects only where it is, not along the line through it.

What sets it apart from a floating-point geometry program is the panel on
the right. Every object is also evaluated **exactly**, over eqn's real
algebraic numbers, so two circles of radius 2 around `(-1, 0)` and `(1, 0)`
meet at `(0, sqrt(3))`, a number no `f64` holds,
and the line through two points is an equation with rational coefficients.

```sh
cd geometry
cargo run -p geometry-app --release   # the board; needs the gpui system libraries
cargo test -p geometry-core           # the model, no GUI
```

The toolchain is stable 1.100 (`rust-toolchain.toml`), because gpui tracks
the latest stable and the nightly pinned for the eqn crates is too old for
it.

## How it works

`geometry-core` is a list of objects that depend on earlier ones
(`Construction`) and one geometry written once over a `Scalar` trait:

| Scalar | When | Cost |
| --- | --- | --- |
| `f64` | every frame of a drag | microseconds |
| `Constructible` | after the mouse is released, on a background thread | microseconds to a few hundred milliseconds, see below |
| `RealAlgebraic` | tests only, as a cross-check of `Constructible` | milliseconds to forever |

`Constructible` is eqn's `eqn_poly::constructible`: an element of a tower of
square roots, the numbers a straightedge and compass can reach. Every number a
construction produces is one, because a line meets a circle, and two circles
meet, in a point one square root away from the data. The arithmetic stays at
degree `2^n` for a tower of `n` roots, where a real algebraic number pays a
resultant and a factorization for every operation. The numbers of one
evaluation share a tower, so `Scalar` has an associated `Context` (the tower
for `Constructible`, nothing for the rest) that `square_root` extends.
A free point has rational coordinates and snaps to a grid whose spacing
follows the zoom (halves, quarters, ... up to 1/64), so what is dragged is
exactly what is computed. A meeting of a line and a circle is the solution
of a quadratic, and branch 0 or 1 says which of the two roots.

## Showing the exact values

The panel does not print strings. `Shape::description()` returns eqn's own
`Math` tree (the neutral expression tree behind its Unicode and LaTeX
printers). The app writes that tree as LaTeX through eqn, lays it out with
[RaTeX](https://github.com/erweixin/RaTeX), a KaTeX-compatible layout engine,
and paints the result itself in `app/src/tex_view.rs`. So the formulas get
TeX's spacing, display-style fractions, radicals that fit their contents and
brackets that stretch around a fraction.

RaTeX only produces a list of glyphs, rules and paths in em units. The app
fills each glyph from its outline in the KaTeX fonts (embedded through
`ratex-katex-fonts`, SIL Open Font License) with `ttf-parser`, instead of going
through gpui's text system, so a face can never be mistaken for another one of
its family and a glyph sits exactly where the layout put it.

Two small things are done on eqn's side, in `app/src/math_view.rs`: a
`Printer` that writes `sqrt(x)` as `\sqrt{x}` (eqn's own LaTeX printer does
not yet) and writes a fraction beside a radical as `\frac{5}{16}\sqrt{3}`
without brackets. If RaTeX rejects a formula, the panel falls back to the
plain two-dimensional layout in the same file, which uses gpui elements and the
interface font.

## Limits

- **Exact values grow when constructions nest.** Each meeting that uses an
  earlier irrational point adds a square root, so the number of terms doubles
  with every step. Measured in release mode on a chain of line-circle
  meetings with `Constructible`: depth 4 is 1.7 ms, depth 6 is 24 ms, depth
  8 is 0.35 s, and the exact coordinate then writes 80 000 characters
  (`cargo test -p geometry-core --release -- --ignored --nocapture chained`).
  With `RealAlgebraic` depth 3 was 0.75 s and depth 4 did not finish in five
  minutes. The time is no longer the limit but the length: a description
  longer than 300 characters is not shown, and the panel gives the
  approximation and the length instead. The board keeps drawing from `f64`,
  and the panel stays grey until the exact result arrives. A newer drag stops
  an older job before its next object, but a single object cannot be
  interrupted.
- No rays, angles, tangents, loci, save or load yet. Undo restores the
  construction before the last change.
- A point cannot be attached to a curve, only placed freely.
- Which of the two meetings is branch 0 depends on the orientation of the
  line (direction `(-b, a)`), so two points can swap names when a drag turns
  a line around.
