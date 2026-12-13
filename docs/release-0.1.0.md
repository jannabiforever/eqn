# eqn v0.1.0 release spec

Status: agreed 2026-12-13. Based on `main` at 316ac2c.

## 1. What 0.1.0 is

The first public release of eqn: algebraic structures as types, a rewriter
per law set, and solvers that use only the declared laws. The headline for
0.1.0 is **exact algebra over Z, Q, F_p and F_{p^n}, polynomial arithmetic,
gcd, resultants and factorization, and equation solving in groups and
polynomial rings**.

0.x semver applies: any 0.2 may break the API. 0.1.0 promises only that what
is documented works as documented.

## 2. Crates in scope

All crates share one version (`workspace.package.version`) and are released
together.

| Crate | 0.1.0 | Contents that ship |
| --- | --- | --- |
| `eqn-parser` | ships | Lexer, grammar, `Ast`, `FromAst` |
| `eqn-macros` | ships | `Set`, `BinaryOperator` and law-marker derives |
| `eqn-core` | ships | `Set`, operators, law markers, `Map`, `Symbol`, `Expression`/`Rewriter`, `Quotient`/`NormalForm`/`Congruence`, `Equation`/`SolutionSet`/`Solver`, `N`, `Z`, `Q` |
| `eqn-algebra` | ships | Monoid to algebra hierarchy, quotients, domain traits (`IntegralDomain`, `GcdDomain`, `UFD`, `EuclideanDomain`), `Frac<R>`, `Fp<P>`, `GroupSolver`, `AbelianGroupSolver` |
| `eqn-poly` | ships | `PolynomialRing<R>`, `Univariate<R>`, `F_{p^n}`, univariate and multivariate factorization over Z, Q, F_p, subresultant gcd and resultants, `LinearSolver` and `PolynomialSolver` (PRs #47, #48) |
| `eqn-analysis` | ships, experimental | `ElementaryExpr<F>` and differentiation |
| `eqn-diffgeom` | ships, experimental | `Manifold`, `DifferentialForm`, `Chart`, exterior derivative |
| `eqn` (facade) | ships | One `pub use eqn_x as x;` per crate, nothing else |

### Release blockers (feature)

- PR #47 `LinearSolver` and PR #48 `PolynomialSolver` merged. Without them
  the release cannot solve anything outside a group, which the README calls
  "the work ahead".

### Not blockers

- Wang's EEZ multivariate Hensel lifting. It speeds up factoring; the
  current bivariate Hensel plus Kronecker path is correct. Lands in 0.1.x or
  0.2 without API change if it stays internal.

## 3. Explicitly out of scope for 0.1.0

- Systems of equations: matrices, linear algebra, Gröbner bases
- Algebraic numbers and roots of irreducible factors of degree > 1
  (`PolynomialSolver` returns only roots of linear factors)
- Reals (issue #35), series, limits, integration
- Display / pretty printing of expressions
- Topology (issue #22)
- Big primes in `Fp<P>` (u64 with trial-division primality)
- Piecewise `SolutionSet` beyond `Condition`

These go in the README's "Known limitations" section.

## 4. Publish-readiness checklist

Tracked in the [v0.1.0 milestone](https://github.com/jannabiforever/eqn/milestone/1):
manifests #54, MSRV #55, facade #56, experimental crates #57, API docs
#58, README #59, API review #60 (with #15, #20), release #61. This list is
the scope; the issues carry the status.

### Manifests
- [ ] `workspace.package`: `license = "MIT"`, `repository`, `homepage`,
      `authors` (or omit), `rust-version`, `readme`
- [ ] Each crate: `description`, `keywords` (max 5), `categories`
      (`mathematics`, `science`), inherit the workspace fields
- [ ] Every `eqn-*` entry in `[workspace.dependencies]` gets
      `version = "0.1.0"` next to `path` (today `cargo package` fails:
      "dependency `eqn-macros` does not specify a version"). Done in #52;
      knope keeps these in lockstep from then on
- [ ] Add `eqn-diffgeom` to `[workspace.dependencies]`
- [ ] Crate-level docs of `eqn-analysis` and `eqn-diffgeom` say they are
      experimental and may break in 0.2
- [ ] Add `crates/eqn` facade; amend `.pattern/007` with the facade as its
      one exception
- [ ] `rust-version`: edition 2024 needs >= 1.85. Pick the oldest stable
      that passes and add it to CI (`cargo +<msrv> check --workspace`)

### Docs
- [ ] Crate-level `//!` docs on every published crate (they render as the
      docs.rs front page)
- [ ] Public items documented. Today `-W missing_docs` reports 112
      (algebra), 36 (core), 31 (poly), 21 (analysis), 17 (parser), 12
      (diffgeom). Then turn on `#![warn(missing_docs)]` so CI keeps it at 0
- [ ] `cargo doc --workspace --no-deps` with 0 warnings (4 today)
- [ ] README: crates table updated for domain traits, factoring, gcd,
      solvers; a polynomial factoring/solving example; install snippet;
      Known limitations; fix "Univariate<F>, dense F[x] over a field" (now
      any commutative ring)
- [ ] Per-crate README (or `readme = "../../README.md"`)
- [ ] README examples compiled as doctests (`#![doc = include_str!]` or
      a test) so they cannot rot

### API review
- [ ] Walk every `pub` item per crate; make internals `pub(crate)`
- [ ] Rename `Rewriter::rewrited_expr` (typo) before it is frozen
- [ ] Rule 009 text says `Z` wraps i64; it is `BigInt`. Fix the doc
- [ ] Issue #20 (runtime `assert!` to compile-time) and #15 (proc-macro
      TODOs): triage which, if any, change public signatures; those go
      before 0.1.0, the rest after
- [ ] Panics: public functions that can panic say so in a `# Panics`
      section (20 source files use `assert!`/`panic!`)

### Release process
- [ ] Change tracking via knope change files (#52): each crate-changing PR
      adds `.changeset/*.md`, CI enforces it, and `CHANGELOG.md` is
      generated, never hand-edited
- [ ] `knope prepare-release --override-version 0.1.0` on a branch writes
      the 0.1.0 `CHANGELOG.md` entry and bumps nothing; merge it as a
      release PR labelled `no changeset`
- [ ] Close superseded PR #27 and stale issues (#35 if `R` is gone)
- [ ] `cargo publish --dry-run` for each crate in dependency order:
      parser, macros, core, algebra, poly, analysis, diffgeom, eqn
- [ ] Tag `v0.1.0`, GitHub release with the changelog entry
- [ ] Publish in the order above (only with explicit go-ahead)
- [ ] Optional: a `release.yml` workflow that runs the dry-run on tags

## 5. Decisions

1. `eqn-analysis` and `eqn-diffgeom` ship in 0.1.0, marked experimental.
2. An `eqn` facade crate ships, re-exporting each crate as a module. It is
   the one stated exception to `.pattern/007`.
3. All crates move in lockstep on `workspace.package.version`.
4. Releases are prepared with knope from per-PR change files (#52); see
   `CONTRIBUTING.md`.
