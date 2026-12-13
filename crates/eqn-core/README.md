# eqn-core

The vocabulary of [eqn](https://github.com/jannabiforever/eqn): sets,
binary operators and the laws they obey as marker traits, expressions and
rewriters, quotients by a normal form, and equations with their solvers.

Every other eqn crate is written in these terms. A law is a marker trait
on an operator, so a function that needs associativity says so in its
bounds, and an operator that does not declare it cannot be passed in. The
concrete structures (groups, rings, fields) and their rewriters live in
`eqn-algebra`; this crate holds what they share.

## Status

Pre-1.0: any release may change the public API. The crate compiles on
stable Rust.

## Install

```toml
[dependencies]
eqn-core = { git = "https://github.com/jannabiforever/eqn" }
```

## A quick look

An operator is a type. Deriving `BinaryOperator` gives it a domain, a
spelling and its function; the derives `Associative` and `Commutative`
declare the laws, and the optional `identity` and `inverse` give it the
`Identity` and `Inverse` structure.

```rust
use std::ops::{Add, Neg};

use eqn_core::op::{Associative, BinaryOperator, Commutative, Identity, Inverse};

#[derive(Associative, BinaryOperator, Commutative)]
#[operator(domain = i64, symbol = "+", apply = Add::add, identity = 0, inverse = Neg::neg, inverse_symbol = "-")]
struct Sum;

assert_eq!(Sum::apply(2, 3), 5);
assert_eq!(Sum::identity(), 0);
assert_eq!(Sum::inverse(4), -4);
```

A quotient set is a set together with a normal form that picks one
representative in each class, so equality of classes is equality of
representatives. Here the integers modulo 2.

```rust
use eqn_core::quotient::{NormalForm, Quotient};
use eqn_core::set::Z;

struct Mod2;

impl NormalForm<Z> for Mod2 {
    fn reduce(element: Z) -> Z {
        ((element % 2) + 2) % 2
    }
}

type Parity = Quotient<Z, Mod2>;

assert_eq!(Parity::new(Z::from(7)), Parity::new(Z::from(-3)));
assert_ne!(Parity::new(Z::from(7)), Parity::new(Z::from(4)));
assert_eq!(Parity::new(Z::from(7)).representative(), &Z::from(1));
```

The integers `Z` and naturals `N` have arbitrary size.

```rust
use eqn_core::set::Z;

let big = Z::from(2).pow(200);
assert!(big > Z::from(i128::MAX));
```

## Where to go next

- **API docs**: `cargo doc -p eqn-core --open`; each trait states the law
  it declares and how to test it.
- **`eqn-algebra`**: monoids through fields, built on these traits, with
  their rewriters and solvers.
- **[eqn](https://github.com/jannabiforever/eqn)**: the workspace README,
  with the design and the other crates.

## License

[MIT](https://github.com/jannabiforever/eqn/blob/main/LICENSE). A
contribution is licensed under the same terms.
