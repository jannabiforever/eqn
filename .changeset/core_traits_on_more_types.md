---
default: minor
---

# Core traits on more types

`Ast`, `Token`, `Assoc`, `Role`, `ExtendedInteger` and `Math` implement
`Hash`, and `ParseError` implements `Clone` and `Eq`. `Letter` displays as its
generator or the generator to the power `-1`, and `CyclicSubgroup` displays as
its generator in angle brackets.
