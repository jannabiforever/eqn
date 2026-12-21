# eqn-verified

Proofs, checked by [Verus](https://github.com/verus-lang/verus), of laws
that `eqn` declares and tests.

In `eqn` a law is a marker trait: `impl Associative for ZAdd {}` is a claim,
and a test exercises it on some elements. Here the marker is a trait with a
proof obligation, so the impl does not exist without a proof that holds for
every element:

```text
pub trait Associative: BinaryOperator {
    proof fn associative(a: Self::Domain, b: Self::Domain, c: Self::Domain)
        requires a.is_element(), b.is_element(), c.is_element(),
        ensures Self::apply(Self::apply(a, b), c) == Self::apply(a, Self::apply(b, c));
}
```

## Status

An experiment. No `eqn` crate depends on this package, it is not a member
of the workspace and it is not published. It restates the traits of
`eqn_core::op` and `eqn_core::quotient` instead of importing them, so a
proof here is about the restatement: nothing checks that it agrees with
the crate it mirrors.

## Checking the proofs

Unpack a [Verus release](https://github.com/verus-lang/verus/releases),
the one `.github/workflows/verus.yml` names, put it on `PATH`, install the
toolchain `verus --version` asks for, and run, in this directory:

```sh
verus --crate-type=lib src/lib.rs
```

The proofs are erased by an ordinary compiler, so the executable part
builds and runs on the toolchains `eqn` supports:

```sh
cargo +stable test
```

## A quick look

The rewriter of `monoid` runs as ordinary Rust. Over the additive monoid of
`F_7` it splices nested sums, drops zeros and folds adjacent constants:

```rust
use eqn_verified::monoid::{MonoidExpr, Symbol};
use eqn_verified::prime_field::{Fp, FpAdd};

type Sum = MonoidExpr<(FpAdd<7>,)>;

// (3 + 5) + x + 0
let sum = Sum::Op(vec![
    Sum::Op(vec![Sum::Const(Fp::new(3)), Sum::Const(Fp::new(5))]),
    Sum::Symbol(Symbol { name: 0 }),
    Sum::Const(Fp::new(0)),
]);

// 1 + x
let Sum::Op(terms) = sum.normalized() else { unreachable!() };
assert!(matches!(terms.as_slice(), [Sum::Const(Fp { value: 1 }), Sum::Symbol(_)]));
```

What Verus proves about `normalized` is its contract: under every
assignment of elements to the symbols, the result has the value of the
input. The proof uses associativity and the identity law of the monoid and
nothing else, for every monoid at once.

## What is proven

| Module | Statement |
| --- | --- |
| `integers` | The laws of `ZAdd` and `ZMul` on the mathematical integers, and distributivity. |
| `quotient` | The quotient of an operation by a congruence inherits associativity, commutativity, identity, inverses and distributivity. |
| `residues` | Reduction modulo `n` is a congruence for `ZAdd` and `ZMul`, so `Z/nZ` is a commutative ring by the theorems of `quotient`. |
| `ring` | `a * 0 == 0 * a == 0` in every ring. |
| `prime_field` | The arithmetic of `Fp<P>` on machine words does not overflow and satisfies the commutative ring laws; trial division decides primality. |
| `monoid` | The order-preserving monoid rewriter preserves the value of an expression. |

## What is assumed

- Verus, the SMT solver behind it, and the Rust compiler.
- That the restated traits and the copied code say what `eqn` says.
- For the integers, that `num_bigint::BigInt` computes on the mathematical
  integers. The proofs are about `int`, the type of the specification
  language, and say nothing about the code of `num-bigint`.

Not proven: that a nonzero residue of `Fp<P>` has an inverse, and the
rewriters that use commutativity or more than one operation.

## License

MIT, as the rest of the repository. See [LICENSE](https://github.com/jannabiforever/eqn/blob/main/LICENSE).
