# eqn-macros

Derive macros for the traits of
[`eqn-core`](https://github.com/jannabiforever/eqn/tree/main/crates/eqn-core):
`Set` and `BinaryOperator`, which also declares the `Associative` and
`Commutative` laws.

Depend on `eqn-core`, not on this crate. The generated code names its
traits through `::eqn_core`, and `eqn-core` re-exports each derive next to
the trait it implements: `eqn_core::set::Set` and
`eqn_core::op::BinaryOperator`.

## Status

Pre-1.0: any release may change the public API. The crate compiles on
stable Rust.

## Install

```toml
[dependencies]
eqn-core = { git = "https://github.com/jannabiforever/eqn" }
```

## A quick look

`Set` declares a type a set; it needs `Clone`, `Eq` and `Debug`.

```rust
use eqn_core::set::Set;

#[derive(Clone, Debug, Eq, PartialEq, Set)]
enum Sign {
    Plus,
    Minus,
}
```

`BinaryOperator` reads the `operator` attribute: the `domain`, the
`symbol` it is spelled with, and the function to `apply`. `identity` and
`inverse` are optional and add the `Identity` and `Inverse` impls; an
`inverse` needs an `inverse_symbol`. The flags `associative` and
`commutative` declare those laws; a law that holds only under a hypothesis
takes it as where-predicates, as in `commutative(I::Ring: CommutativeRing)`.
The crate that declares a law should test it.

```rust
use std::ops::Mul;

use eqn_core::op::{BinaryOperator, Identity};

#[derive(BinaryOperator)]
#[operator(domain = u64, symbol = "*", apply = Mul::mul, identity = 1, associative, commutative)]
struct Product;

assert_eq!(Product::apply(6, 7), 42);
assert_eq!(Product::identity(), 1);
assert_eq!(<Product as BinaryOperator>::SYMBOL, "*");
```

## Where to go next

- **[`eqn-core`](https://github.com/jannabiforever/eqn/tree/main/crates/eqn-core)**:
  the traits these macros implement and the laws each one declares.
- **[eqn](https://github.com/jannabiforever/eqn)**: the workspace README,
  with the design and the other crates.

## License

[MIT](https://github.com/jannabiforever/eqn/blob/main/LICENSE). A
contribution is licensed under the same terms.
