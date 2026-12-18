# Modularity

`scripts/check-modularity.py` runs in CI (job `modularity`) and fails when the
workspace gets less modular. It measures four things and gates on all four.

| Measure | How it is counted | CI gate |
|---|---|---|
| Crate layering | Normal dependencies between workspace crates, from `cargo metadata`. Dev and build dependencies are ignored. | A crate depends only on a strictly lower layer in `crates.toml`; a `stable` crate never depends on an `experimental` one; every crate is classified. |
| Registration | A published crate (no `publish = false`) is in `[workspace.dependencies]`, `knope.toml` and the list in `scripts/check-fresh-consumers.sh`. | Missing from any of them, unless `crates.toml` carries a `waiver` for it. |
| Module edges | For each crate, `a -> b` when non-test code in top-level module `a` names `crate::b`. Code under `#[cfg(test)]` and out-of-line `tests` modules does not count. Items defined in `lib.rs` do not count. | An edge that is not in `modules.json`. |
| Module cycles | Modules that lie on a dependency cycle (strongly connected components of more than one module). | A module that was not on a cycle in `modules.json` is now. |

Reported in the CI summary but not gated: non-test code lines and module count
per crate. Size is the reason to split a crate, not a rule to obey, and a gate
on it would block ordinary feature work in `eqn-poly` and `eqn-algebra`.

## Changing the baseline

`modules.json` is a ratchet: it records the edges and cycles that exist today.
New ones fail CI; removing one passes, and the script prints a notice. After
removing a dependency run `scripts/check-modularity.py --update` and commit the
smaller `modules.json`. Adding a dependency on purpose means the same command
plus a sentence in the PR on why the module may now depend on that one.

A new crate gets a layer and tier in `crates.toml`. A `waiver` is for a crate
that is not registered yet; delete it when the registration lands.

## Targets

Gates only stop regressions. The values the long-term modularization work
aims for, and where they stand now:

| Target | Now |
|---|---|
| No module cycles in any crate | `eqn-algebra`: ring, field, algebra, module; `eqn-core`: map, set |
| No registration waivers | `eqn-clifford`, `eqn-physics` |
| No crate over 5,000 non-test code lines | `eqn-algebra` 5,926; `eqn-poly` 7,970 |
