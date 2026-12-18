---
default: minor
---

# Free modules over a ring

`eqn_algebra::module::free` adds `Vector<R, B>`, the elements of the free module on generators of type `B` over a ring `R`, with `FreeModule<R, B>` as its `Module` and `VectorAdd<R, B>` as its addition. Vectors are finite sums of generators with nonzero coefficients, so equality of vectors is structural equality.
