# eqn-analysis

Elementary functions for [eqn](https://github.com/jannabiforever/eqn):
expressions over a field closed under `exp`, `log`, `sin`, `cos`, integer
powers and differentiation, with a rewriter that eliminates every
derivative.

The functions over a field form a differential ring, and differentiation
is its derivation: the unevaluated derivative `D(f, x)` is a node of the
expression tree, and rewriting replaces it by the derivative it denotes.
`eqn-diffgeom` builds the exterior derivative on this ring.

## Status

Experimental: expect larger changes here than in the rest of eqn, in any
release. The rewriter applies the identities `exp(log(x)) = x` and
`x x^-1 = 1` without stating the domain on which they hold. Integration
and series are outside the crate. The crate compiles on stable Rust.

## Install

```toml
[dependencies]
eqn-algebra = { git = "https://github.com/jannabiforever/eqn" }
eqn-analysis = { git = "https://github.com/jannabiforever/eqn" }
eqn-core = { git = "https://github.com/jannabiforever/eqn" }
```

## A quick look

Differentiation is a rewrite: the rewriter eliminates `D(f, x)` by the
chain rule, and treats every symbol other than `x` as a constant.

```rust
use eqn_algebra::operator_impl::{QAdd, QMul};
use eqn_analysis::ElementaryExpr;
use eqn_analysis::rewriter::ElementaryRewriter;
use eqn_core::rewriter::Expression;

type Expr = ElementaryExpr<(QAdd, QMul)>;
let rewrite = |src: &str| src.parse::<Expr>().unwrap().rewritten(&ElementaryRewriter::new());

assert_eq!(rewrite("D(exp(2 x), x)"), rewrite("2 exp(2 x)"));
assert_eq!(rewrite("D(x y, y)"), rewrite("x"));
assert_eq!(rewrite("D(D(x^3, x), x)"), rewrite("6 x"));
```

The same rewriter puts any expression in a normal form, so two
expressions are equal as functions when it can show it by expansion and
the identities of the elementary functions.

```rust
use eqn_algebra::operator_impl::{QAdd, QMul};
use eqn_analysis::ElementaryExpr;
use eqn_analysis::rewriter::ElementaryRewriter;
use eqn_core::rewriter::Expression;

type Expr = ElementaryExpr<(QAdd, QMul)>;
let rewrite = |src: &str| src.parse::<Expr>().unwrap().rewritten(&ElementaryRewriter::new());

assert_eq!(rewrite("(x + 1)^2"), rewrite("x^2 + 2 x + 1"));
assert_eq!(rewrite("x^3 x^-1"), rewrite("x^2"));
assert_eq!(rewrite("exp(0) + cos(0)"), rewrite("2"));
```

The derivation of the differential ring is the same differentiation,
applied at once instead of through a `D` node.

```rust
use eqn_algebra::operator_impl::{QAdd, QMul};
use eqn_algebra::ring::differential::DifferentialRing;
use eqn_analysis::rewriter::ElementaryRewriter;
use eqn_analysis::{ElementaryExpr, ElementaryFunctionRing};
use eqn_core::rewriter::Expression;
use eqn_core::symbol::Symbol;

type Expr = ElementaryExpr<(QAdd, QMul)>;
type Functions = ElementaryFunctionRing<(QAdd, QMul)>;

let f = "sin(x) cos(x)".parse::<Expr>().unwrap();
let rewriter = ElementaryRewriter::new();

assert_eq!(
    Functions::derive(f, &Symbol::new("x")).rewritten(&rewriter),
    "cos(x)^2 - sin(x)^2".parse::<Expr>().unwrap().rewritten(&rewriter)
);
```

## Where to go next

- **API docs**: `cargo doc -p eqn-analysis --open`.
- **`eqn-diffgeom`**: differential forms whose 0-forms are these
  functions.
- **[eqn](https://github.com/jannabiforever/eqn)**: the workspace README,
  with the design and the other crates.

## License

[MIT](https://github.com/jannabiforever/eqn/blob/main/LICENSE). A
contribution is licensed under the same terms.
