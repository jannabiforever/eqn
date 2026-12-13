# eqn-diffgeom

Differential forms for [eqn](https://github.com/jannabiforever/eqn): a
manifold known through its ring of functions, coordinate charts, the wedge
product and the exterior derivative `d`.

A manifold is a differential ring of functions and a dimension. A chart
names one coordinate per dimension, and its derivations `\partial_i` give
the exterior derivative. `d^2 = 0` is not a rule the rewriter applies: it
follows from the derivations commuting, so it holds over any ring of
functions whose derivations do.

## Status

Experimental: expect larger changes here than in the rest of eqn, in any
release. Forms are written in one chart; maps between manifolds, pullbacks,
integration and the Hodge star are outside the crate. The crate compiles
on stable Rust.

## Install

```toml
[dependencies]
eqn-algebra = { git = "https://github.com/jannabiforever/eqn" }
eqn-analysis = { git = "https://github.com/jannabiforever/eqn" }
eqn-core = { git = "https://github.com/jannabiforever/eqn" }
eqn-diffgeom = { git = "https://github.com/jannabiforever/eqn" }
```

## A quick look

The plane with elementary functions over the rationals is a manifold.
`d` of a 0-form is its differential in the chart, `d(x y) = y dx + x dy`,
and applying `d` twice gives zero. The wedge product is graded
commutative: 1-forms anticommute, so `dy \wedge dx = -dx \wedge dy` and
`dx \wedge dx = 0`.

```rust
use eqn_algebra::operator_impl::{QAdd, QMul};
use eqn_analysis::ElementaryFunctionRing;
use eqn_analysis::rewriter::ElementaryRewriter;
use eqn_core::rewriter::Expression;
use eqn_core::symbol::Symbol;
use eqn_diffgeom::rewriter::GradedCommutativeRewriter;
use eqn_diffgeom::{Chart, DifferentialForm, Manifold};

struct Plane;

impl Manifold for Plane {
    type Functions = ElementaryFunctionRing<(QAdd, QMul)>;
    const DIM: usize = 2;
}

let chart = Chart::<Plane>::new([Symbol::new("x"), Symbol::new("y")]);
let rewriter = GradedCommutativeRewriter::new(chart, ElementaryRewriter::new());
let rewrite = |src: &str| {
    src.parse::<DifferentialForm<Plane>>().unwrap().rewritten(&rewriter)
};

assert_eq!(rewrite("d(x y)"), rewrite("y dx + x dy"));
assert_eq!(rewrite("d(sin(x) y^2)"), rewrite("cos(x) y^2 dx + 2 sin(x) y dy"));
assert_eq!(rewrite("d(d(x^2 y))"), rewrite("0"));

assert_eq!(rewrite(r"dx \wedge dy + dy \wedge dx"), rewrite("0"));
assert_eq!(rewrite(r"dx \wedge dx"), rewrite("0"));
assert_eq!(rewrite(r"d(x y \wedge dx)"), rewrite(r"-x dx \wedge dy"));
```

## Where to go next

- **API docs**: `cargo doc -p eqn-diffgeom --open`; the `FromAst` impl of
  `DifferentialForm` gives the syntax of forms (`dx`, `d(...)`, `\wedge`).
- **`eqn-analysis`**: the ring of elementary functions used as 0-forms
  above.
- **[eqn](https://github.com/jannabiforever/eqn)**: the workspace README,
  with the design and the other crates.

## License

[MIT](https://github.com/jannabiforever/eqn/blob/main/LICENSE). A
contribution is licensed under the same terms.
