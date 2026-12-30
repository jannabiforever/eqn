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
| `RealAlgebraic` | after the mouse is released, on a background thread | milliseconds to forever |

A free point has rational coordinates and snaps to a grid whose spacing
follows the zoom (halves, quarters, ... up to 1/64), so what is dragged is
exactly what is computed. A meeting of a line and a circle is the solution
of a quadratic, and branch 0 or 1 says which of the two roots.

## Showing the exact values

The panel does not print strings. `Shape::description()` returns eqn's own
`Math` tree (the neutral expression tree behind its Unicode and LaTeX
printers), and `app/src/math_view.rs` lays that tree out in two dimensions
with gpui elements: stacked fractions, a radical with its overbar, raised
exponents, parentheses that grow beside a fraction. The same tree prints as
Unicode text (`Description::text`) or as LaTeX through eqn, so copying a
value out as LaTeX needs no new code. Only the node kinds that exact
geometry produces are drawn this way; any other node falls back to eqn's
one-line Unicode.

## Limits

- **Exact evaluation is slow when constructions nest.** Each meeting that
  uses an earlier irrational point adds a square root, so the degree
  doubles. Measured in release mode on a chain of line-circle meetings:
  depth 1 is 3 ms, depth 2 is 22 ms, depth 3 is 0.75 s, depth 4 did not
  finish in five minutes (`cargo test -p geometry-core --release --
  --ignored --nocapture chained`). The board keeps drawing from `f64` and
  the panel stays grey until the exact result arrives. A newer drag stops an
  older job before its next object, but a single object cannot be
  interrupted. The fix is a worker process that can be killed.
- No rays, angles, tangents, loci, save or load yet. Undo restores the
  construction before the last change.
- A point cannot be attached to a curve, only placed freely.
- Which of the two meetings is branch 0 depends on the orientation of the
  line (direction `(-b, a)`), so two points can swap names when a drag turns
  a line around.
