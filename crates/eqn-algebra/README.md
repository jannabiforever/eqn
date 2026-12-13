# eqn-algebra

The algebraic structures of [eqn](https://github.com/jannabiforever/eqn),
from monoids to fields, each with the rewriter that uses exactly its laws:
groups, rings, integral, GCD, unique factorization and Euclidean domains,
fields, modules and algebras, and their quotients.

A structure is a tuple of operators from `eqn-core` together with the laws
that distinguish it from the one below; `(ZAdd, ZMul)` is the ring of
integers. A relation between structures is a blanket impl, so a Euclidean
domain is a GCD domain and a field is a Euclidean domain without anyone
saying so. A rewriter or solver is written for one structure and uses its
laws and no others.

## Status

Pre-1.0: any release may change the public API. The crate compiles on
stable Rust. Solving is limited to one equation in one unknown in a group;
polynomial equations are solved by `eqn-poly`. The prime of a prime field
`Fp<P>` is a `u64`.

## Install

```toml
[dependencies]
eqn-core = { git = "https://github.com/jannabiforever/eqn" }
eqn-algebra = { git = "https://github.com/jannabiforever/eqn" }
```

## A quick look

A rewriter uses only the laws of the structure it is written for.
`x y - y x` vanishes in a commutative ring; the ring rewriter does not
assume commutativity and leaves it alone.

```rust
use eqn_algebra::operator_impl::{ZAdd, ZMul};
use eqn_algebra::ring::RingExpr;
use eqn_algebra::ring::rewriter::{CommutativeRingRewriter, RingRewriter};
use eqn_core::rewriter::Expression;

type Expr = RingExpr<(ZAdd, ZMul)>;

let commutator = "x y - y x".parse::<Expr>().unwrap();
let zero = "0".parse::<Expr>().unwrap();

assert_eq!(commutator.rewritten(&CommutativeRingRewriter::new()), zero);
assert_ne!(commutator.rewritten(&RingRewriter::new()), zero);
```

Solvers follow the same rule. Solving `x + y - x = 3` for `y` takes
cancelling `x` against `-x` across `y`, which needs commutativity: the
abelian group solver answers `3`, and the group solver answers the
conjugate `-x + 3 + x`.

```rust
use eqn_algebra::group::GroupExpr;
use eqn_algebra::group::solver::{AbelianGroupSolver, GroupSolver};
use eqn_algebra::operator_impl::ZAdd;
use eqn_core::solver::{Equation, SolutionSet};
use eqn_core::symbol::Symbol;

type Expr = GroupExpr<(ZAdd,)>;

let equation = "x + y - x = 3".parse::<Equation<Expr>>().unwrap();
let y = Symbol::new("y");

assert_eq!(
    equation.clone().solve_for(&y, &AbelianGroupSolver::new()),
    SolutionSet::Finite(vec!["3".parse().unwrap()])
);
assert_eq!(
    equation.solve_for(&y, &GroupSolver::new()),
    SolutionSet::Finite(vec!["-x + 3 + x".parse().unwrap()])
);
```

The integers are a Euclidean domain, so they are a GCD domain by the
Euclidean algorithm, and a unique factorization domain whose `factor` gives
a unit and powers of primes.

```rust
use eqn_algebra::operator_impl::{ZAdd, ZMul};
use eqn_algebra::ring::domain::{GcdDomain, UniqueFactorizationDomain};
use eqn_core::set::Z;

type Integers = (ZAdd, ZMul);

assert_eq!(Integers::gcd(Z::from(84), Z::from(-36)), Z::from(12));

let factorization = Integers::factor(Z::from(-360));
assert_eq!(factorization.unit, Z::from(-1));
assert_eq!(factorization.factors.len(), 3);
assert_eq!(factorization.product(), Z::from(-360));
```

The rationals are the field of fractions of the integers: a quotient of
fractions by equality of ratios, each class held in lowest terms.

```rust
use eqn_algebra::field::fraction::Q;

assert_eq!("6/4".parse::<Q>().unwrap(), "3/2".parse::<Q>().unwrap());
assert_eq!("-6/-4".parse::<Q>().unwrap(), "3/2".parse::<Q>().unwrap());
```

The characteristic of a prime field is a const generic, and its primality
is checked when the program compiles: `Fp<4>` is not a field, so an
element of it does not compile.

```rust
use eqn_algebra::field::Fp;

assert_eq!(Fp::<7>::new(10), Fp::<7>::new(3));
```

```rust,compile_fail
use eqn_algebra::field::Fp;

let _ = Fp::<4>::new(1);
```

## Where to go next

- **API docs**: `cargo doc -p eqn-algebra --open`; each structure states
  its hypotheses and laws.
- **`eqn-poly`**: polynomial rings over these structures, finite fields
  `F_{p^n}`, factoring and polynomial solving.
- **[eqn](https://github.com/jannabiforever/eqn)**: the workspace README,
  with the design and the other crates.

## License

[MIT](https://github.com/jannabiforever/eqn/blob/main/LICENSE). A
contribution is licensed under the same terms.
