# Rule 007 - No Re-exports

Re-exports are not recommended because it can corrupt the module structure.

Two exceptions:

- Macro exports from `eqn-core`.
- The `eqn` facade crate, which re-exports each `eqn-*` crate whole as one
  module (`pub use eqn_algebra as algebra;`) and contains nothing else. It
  re-exports crates, never items, so the module structure inside each crate
  is untouched.
