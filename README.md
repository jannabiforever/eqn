<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="https://raw.githubusercontent.com/jannabiforever/eqn/main/assets/logo/eqn-wordmark-dark.svg">
    <img alt="eqn" src="https://raw.githubusercontent.com/jannabiforever/eqn/main/assets/logo/eqn-wordmark-light.svg" height="72">
  </picture>
</p>

# EQN

[![crates.io](https://img.shields.io/crates/v/eqn.svg)](https://crates.io/crates/eqn)
[![docs.rs](https://img.shields.io/docsrs/eqn)](https://docs.rs/eqn)
[![CI](https://github.com/jannabiforever/eqn/actions/workflows/ci.yml/badge.svg)](https://github.com/jannabiforever/eqn/actions/workflows/ci.yml)
[![License: MIT](https://img.shields.io/badge/license-MIT-blue.svg)](https://github.com/jannabiforever/eqn/blob/main/LICENSE)

EQN is a Rust computer algebra library in which every algebraic structure
is a type, and a rewriter or solver may use only the laws its type declares.

## Why

[SymPy](https://www.sympy.org) manipulates expressions and trusts that the
algebra behind them holds. EQN states the algebra first, the way a textbook
does, and the type system holds the author to it. A law the type does not
declare is a law the rewriter cannot use.

- **Structures are types**: a structure is the one below it plus the laws
  that distinguish it, each law a marker trait.
- **Only declared laws**: a rewriter or solver uses the laws of its type and
  no others, so its result is valid in every structure of that type.
- **Relations are inferred**: when mathematics relates two notions, a trait
  bound or blanket impl states it, so a field is a Euclidean domain without
  anyone saying so.
- **Tested, not proven**: a law the compiler cannot check is exercised on
  real elements of every instance. EQN is not a proof assistant.
- **Exact**: integers and rationals have arbitrary size.

## Status

EQN is pre-1.0: any release may change the public API.

- **Stable crates** (`eqn-parser`, `eqn-macros`, `eqn-core`, `eqn-algebra`
  and `eqn-poly`) change their public API incompatibly only in a release
  that bumps the 0.x minor version, such as 0.1 to 0.2. Every such change is
  declared in its pull request and listed in the changelog, and CI checks
  the rule with
  [cargo-semver-checks](https://github.com/obi1kenobi/cargo-semver-checks).
- **Experimental crates** (`eqn-analysis`, `eqn-diffgeom` and
  `eqn-clifford`) ship so they can be tried. Their API may break in any
  release, and they will change more than the rest. The same holds for the
  modules of `eqn` that re-export them.
- The solvers handle one equation in one unknown: equations in a group,
  linear equations over a Euclidean domain, and polynomial equations whose
  roots lie in the coefficient ring. Systems of equations, matrices,
  Groebner bases, algebraic numbers and integration are outside the
  library.
- Expressions print through `Debug` only.

The library compiles on stable Rust.

## Install

```toml
[dependencies]
eqn = "0.1"
```

The `eqn` crate re-exports each crate below as a module, so `eqn-algebra`
is `eqn::algebra` and `eqn-core` is `eqn::core`. Each crate is also
published on its own, for a project that needs only part of the library.

## A quick look

The same expression, rewritten under two structures: the abelian rewriter
may reorder terms, so `x` cancels `-x`; the group rewriter lacks
commutativity and leaves the conjugate alone.

```rust
use eqn::algebra::group::GroupExpr;
use eqn::algebra::group::rewriter::{AbelianGroupRewriter, GroupRewriter};
use eqn::algebra::number::ZAdd;
use eqn::core::rewriter::Expression;
use eqn::core::symbol::Symbol;

let expr = "x + y - x".parse::<GroupExpr<(ZAdd,)>>().unwrap();

assert_eq!(expr.rewritten(&AbelianGroupRewriter::new()), Symbol::new("y").into());
assert_ne!(expr.rewritten(&GroupRewriter::new()), Symbol::new("y").into());
```

A solver answers in the ring it is given: `4 x^2 = 1` has the two roots
`1/2` and `-1/2` over the rationals and none over the integers.

```rust
use eqn::algebra::number::{QAdd, QMul, ZAdd, ZMul};
use eqn::algebra::ring::RingExpr;
use eqn::core::solver::{Equation, SolutionSet};
use eqn::core::symbol::Symbol;
use eqn::poly::solver::PolynomialSolver;

let over_q = "4 x^2 = 1".parse::<Equation<RingExpr<(QAdd, QMul)>>>().unwrap();
let SolutionSet::Finite(roots) = over_q.solve_for(&Symbol::new("x"), &PolynomialSolver::new()) else {
    unreachable!()
};
assert_eq!(roots.len(), 2);

let over_z = "4 x^2 = 1".parse::<Equation<RingExpr<(ZAdd, ZMul)>>>().unwrap();
assert_eq!(
    over_z.solve_for(&Symbol::new("x"), &PolynomialSolver::new()),
    SolutionSet::Finite(vec![])
);
```

A polynomial ring over a unique factorization domain is one itself, so
`factor` exists exactly where unique factorization holds. `x^4 + 1` is
irreducible over the rationals and splits into two quadratics over `F_3`.

```rust
use eqn::algebra::field::PrimeField;
use eqn::algebra::number::{QAdd, QMul};
use eqn::algebra::ring::domain::UniqueFactorizationDomain;
use eqn::poly::Polynomial;
use eqn::poly::univariate::{Univariate, UnivariateRing};

let over_q = Univariate::try_from("x^4 + 1".parse::<Polynomial<(QAdd, QMul)>>().unwrap()).unwrap();
assert_eq!(UnivariateRing::factor(over_q).factors.len(), 1);

let over_f3 = Univariate::try_from("x^4 + 1".parse::<Polynomial<PrimeField<3>>>().unwrap()).unwrap();
assert_eq!(UnivariateRing::factor(over_f3).factors.len(), 2);
```

Differentiation is a rewrite: the rewriter of elementary functions over a
field eliminates every unevaluated derivative `D(f, x)`. Every expression
prints in the syntax it is parsed from, exactly as the tree is, and renders
as LaTeX.

```rust
use eqn::algebra::number::{QAdd, QMul};
use eqn::analysis::ElementaryExpr;
use eqn::analysis::rewriter::ElementaryRewriter;
use eqn::core::print::ToMath;
use eqn::core::rewriter::Expression;

type Expr = ElementaryExpr<(QAdd, QMul)>;

let derivative = "D(x^3/(x + 1), x)".parse::<Expr>().unwrap();
let derivative = derivative.rewritten(&ElementaryRewriter::new());

assert_eq!(derivative.to_string(), "3*x^2/(1 + x) + -1*x^3*(1 + x)^-2");
assert_eq!(
    derivative.latex().to_string(),
    r"\frac{3 x^{2}}{1 + x} - \frac{x^{3}}{\left(1 + x\right)^{2}}"
);
```

## Where to go next

- **API docs**: `cargo doc --workspace --no-deps --open` builds the crate
  docs, which state each structure's hypotheses and laws.
- **[AGENT.md](https://github.com/jannabiforever/eqn/blob/main/AGENT.md)**: the design rules every contribution follows.
- **[.pattern/](https://github.com/jannabiforever/eqn/tree/main/.pattern)**: the binding code patterns, one file each.
- **[Discussions](https://github.com/jannabiforever/eqn/discussions)**:
  questions, ideas and design proposals.

## Crates

| Crate          | Contents                                                                                                                  |
| -------------- | ------------------------------------------------------------------------------------------------------------------------- |
| `eqn-parser`   | The lexer and grammar shared by every expression type.                                                                    |
| `eqn-core`     | `Set`, `BinaryOperator`, the law markers, `Expression` and `Rewriter`, quotients, `Equation` and `Solver`; `N`, `Z`.       |
| `eqn-macros`   | Derives for sets, operators and law markers.                                                                              |
| `eqn-algebra`  | Monoids through fields, modules and algebras, quotients, integral and Euclidean domains, prime fields; group solvers.     |
| `eqn-poly`     | Polynomial rings, `R[x]`, finite fields `F_{p^n}`, gcd and factoring, linear and polynomial solvers.                      |
| `eqn-analysis` | Elementary functions over a field and symbolic differentiation. Experimental.                                              |
| `eqn-clifford` | Clifford algebras of quadratic forms and exterior algebras. Experimental.                                                  |
| `eqn-diffgeom` | Manifolds, differential forms, charts and the exterior derivative. Experimental.                                           |
| `eqn-physics`  | Minkowski space, Dirac matrices and spinors. Experimental, not published.                                                  |
| `eqn`          | All of the above, one module per crate.                                                                                   |

## Building and contributing

```bash
cargo test --workspace
```

CI runs `cargo fmt --check`, `cargo clippy --workspace --all-targets -- -D
warnings`, and the tests on both the pinned nightly and stable; all must
pass, with no warnings allowed. Pull requests also run `cargo-semver-checks`
on the stable crates and `cargo-deny` on the dependencies. The nightly in
`rust-toolchain.toml` is there only for the formatting options in
`.rustfmt.toml`: if the `fmt` job fails, run `cargo fmt` with that toolchain. The examples in this README run
as doctests, so an API change that breaks one fails `cargo test`. A
`flake.nix` and `.devcontainer` provide the toolchain.

Read [CONTRIBUTING.md](https://github.com/jannabiforever/eqn/blob/main/CONTRIBUTING.md) before opening a PR: it points to
the binding rules in [AGENT.md](https://github.com/jannabiforever/eqn/blob/main/AGENT.md) and [.pattern/](https://github.com/jannabiforever/eqn/tree/main/.pattern), and a
PR that changes a crate adds a change file (`knope document-change`) that
becomes its `CHANGELOG.md` entry.

## License

[MIT](https://github.com/jannabiforever/eqn/blob/main/LICENSE). A contribution is licensed under the same terms.
