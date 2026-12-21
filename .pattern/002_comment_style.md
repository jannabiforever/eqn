# Rule 002 - Comment style

## Doc comments

Doc comments, they open with the mathematical object ("A two-sided ideal of a
ring."), state the hypotheses, and then say what the code does with them. They
do not advertise, hedge, or repeat the signature. A `NOTE` marks a deliberate
choice that could be mistaken for an oversight. A `TODO` marks a known gap.
Nothing else is annotated.

**Never make them lie**. As code evolves, too specific, technical comments
could become outdated or misleading. This kind of comments are not allowed
in this project. So be abstract on what's going on. Abstract concept doesn't
change even if the coverage changes. Bad comments, are even worse than no
comments.

For example, this kind of comments:

```rust
/// A natural number. Natural numbers are encoded with usize for convenience.
pub struct NaturalNumber(usize);
```

are very concrete and speicfic about what really is going on, therefore
vulnerable on changes. So instead, do this:

```rust
/// A natural number.
pub struct NaturalNumber(usize);
```

or even this: (in case the name of it represents itself well enough)

```rust
pub struct NaturalNumber(usize);
```

## Design docs: rationale, mental model, examples

eqn is abstract, so a reader meeting `Monoid` or `Rewriter` for the first
time needs more than the definition: why it is shaped this way, how to think
about it, what it is for. The central items of a crate (its root, its
traits, its key types) carry that, in these sections, each only when it has
something to say. Leaf items keep the short form above.

- `# Mental model`: how to picture the object, in terms of mathematics or
  of one other item of this library. One paragraph.
- `# Why this shape`: the design choice and what it buys, stated as the
  invariant it protects ("a law is a bound, so a function that needs it
  cannot be handed an operator that does not declare it"), never as the
  current representation. This is the part that must not rot, so write what
  stays true when the code is rewritten.
- `# Examples`: doctests, never `ignore`. A doctest is the one kind of
  concrete text allowed here, because CI fails when it goes stale. Show
  several uses that differ in kind (a type, a law, a rewriter, a solver),
  not one use three times. Prefer an example that fails to compile when it
  shows what the types forbid (`compile_fail`).
- `# See also`: intra-doc links to the items that use this one or that this
  one is used with, so a reader can find where it matters. Link, never
  list names in prose: a link breaks the build when the target moves, a
  name in prose lies quietly.

Rule of thumb: if the sentence would stay true after replacing the
implementation, it belongs; if not, it is a comment about code and the
rules above apply.

## Comment style

Non-ascii character in this project is considered an anti-pattern. If you need
any mathematical notation, use latex.

```rust
/// Represents a partial derivative expression, \partial_i
pub struct PartialDerivative(usize);
```
