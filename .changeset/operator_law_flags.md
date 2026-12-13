---
default: minor
---

# Declare associativity and commutativity in `#[operator(...)]`

`#[derive(BinaryOperator)]` takes `associative` and `commutative` flags, so an operator's laws sit next to its definition. A law that holds only under a hypothesis lists it as where-predicates, as in `commutative(I::Ring: CommutativeRing)`. These flags are the only way to derive the two markers; write the impl by hand for anything the flags cannot say.
