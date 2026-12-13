# Rule 009 - Naming

A type is a set, so a type is named as its set is named, never after one of
its elements. `Z` is the integers, `Fp<P>` is `\mathbb{F}_p`, and
`Quotient<X, N>` is `X / N`. A name that says "element", "class" or "coset"
names a value, not a type.

A set with a name of its own is its own type, not an alias of a machine
type that only approximates it. `Fp<P>` wraps a `u64` because
`\mathbb{F}_p` is not the 64-bit integers, and the representation can
change without the set changing. An alias is allowed only when the machine
type is exactly the set: `Z` is `BigInt` and `N` is `BigUint`, since both
are unbounded and their arithmetic is the arithmetic of the set. A set with
no symbol of its own is named by the noun for what it contains, in
the singular, as Mathlib does: `Polynomial<R>` is `R[X]`, and `Symbol<D>` is
the set of symbols over `D`.

A structure is the tuple of its operations (Rule 003), named, when it is
named at all, by what it is: `PrimeField<P>` is `(FpAdd<P>, FpMul<P>)` and
`QuotientGroup<N>` is `(QuotientOp<N>,)`. An operator is the set's name
followed by its operation: `ZAdd`, `QMul`, `FpAdd<P>`, `UnivariateMul<F>`. So a
set, its operators and its structure read as one family: `Z`, `ZAdd`,
`ZMul`, `(ZAdd, ZMul)`.
