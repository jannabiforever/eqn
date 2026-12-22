# eqn-poly

Polynomials for [eqn](https://github.com/jannabiforever/eqn): polynomial
rings over any commutative ring, gcd, resultants and factoring where the
coefficients allow them, finite fields `F_{p^n}`, and solvers for linear
and polynomial equations.

The polynomial ring over `R` has the structure that `R` grants it. Over a
GCD domain it is a GCD domain; over a field that factors, or over the
integers, it is a unique factorization domain, so `factor` exists exactly
where unique factorization holds. A solver answers in the ring it is given
and finds the roots that lie in that ring.

## Status

Pre-1.0: any release may change the public API. The crate compiles on
stable Rust. A solver answers with the roots that lie in the coefficient
ring it is given; roots outside it are the business of the algebraic
numbers (`real_algebraic`, `algebraic`), and the module docs say which
of the other modules (Groebner bases, systems, linear differential and
recurrence equations) apply where.

## Install

```toml
[dependencies]
eqn-core = "0.1"
eqn-algebra = "0.1"
eqn-poly = "0.1"
```

## A quick look

Polynomials over the integers form a GCD domain in any number of
variables.

```rust
use eqn_algebra::number::{ZAdd, ZMul};
use eqn_algebra::ring::domain::GcdDomain;
use eqn_poly::{Polynomial, PolynomialRing};

type P = Polynomial<(ZAdd, ZMul)>;

let a = "x^2 - y^2".parse::<P>().unwrap();
let b = "x^2 + 2 x y + y^2".parse::<P>().unwrap();

assert_eq!(PolynomialRing::gcd(a, b), "x + y".parse::<P>().unwrap());
```

Whether a polynomial factors depends on its coefficients: `x^2 - 2` is
irreducible over the rationals and is `(x - 3)(x + 3)` over `F_7`, where
`3^2 = 2`.

```rust
use eqn_algebra::field::PrimeField;
use eqn_algebra::number::{QAdd, QMul};
use eqn_algebra::ring::domain::UniqueFactorizationDomain;
use eqn_poly::Polynomial;
use eqn_poly::univariate::{Univariate, UnivariateRing};

let over_q = Univariate::try_from("x^2 - 2".parse::<Polynomial<(QAdd, QMul)>>().unwrap()).unwrap();
assert_eq!(UnivariateRing::factor(over_q).factors.len(), 1);

let over_f7 = Univariate::try_from("x^2 - 2".parse::<Polynomial<PrimeField<7>>>().unwrap()).unwrap();
assert_eq!(UnivariateRing::factor(over_f7).factors.len(), 2);
```

A linear equation over a Euclidean domain has a root exactly when the
coefficient of the unknown divides the constant: `2 x + 1 = 7` has the
integer root `3`, and `2 x = 1` has none.

```rust
use eqn_algebra::number::{ZAdd, ZMul};
use eqn_algebra::ring::RingExpr;
use eqn_core::solver::{Equation, SolutionSet};
use eqn_core::symbol::Symbol;
use eqn_poly::solver::LinearSolver;

type Equ = Equation<RingExpr<(ZAdd, ZMul)>>;
let x = Symbol::new("x");

assert_eq!(
    "2 x + 1 = 7".parse::<Equ>().unwrap().solve_for(&x, &LinearSolver::new()),
    SolutionSet::Finite(vec!["3".parse().unwrap()])
);
assert_eq!(
    "2 x = 1".parse::<Equ>().unwrap().solve_for(&x, &LinearSolver::new()),
    SolutionSet::Finite(vec![])
);
```

`F_{p^n}` is `F_p[x]` modulo an irreducible polynomial of degree `n`. With a
primitive one, the class of `x` generates the multiplicative group: in
`F_9` it has order `8`.

```rust
use eqn_algebra::ring::SemiRing;
use eqn_poly::finite_field::PrimitiveFiniteField;

type F9 = PrimitiveFiniteField<3, 2>;

let generator = F9::generator();
assert_eq!(F9::pow(generator.clone(), 8), F9::one());
assert!((1..8).all(|k| F9::pow(generator.clone(), k) != F9::one()));
```

## Where to go next

- **API docs**: `cargo doc -p eqn-poly --open`; the factoring module names
  the algorithm used over each coefficient ring.
- **`eqn-algebra`**: the structures a coefficient ring can have, and so
  the operations its polynomial ring gets.
- **[eqn](https://github.com/jannabiforever/eqn)**: the workspace README,
  with the design and the other crates.

## License

[MIT](https://github.com/jannabiforever/eqn/blob/main/LICENSE). A
contribution is licensed under the same terms.
