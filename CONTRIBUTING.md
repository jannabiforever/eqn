# Contributing

Read `AGENT.md` and `.pattern/` before writing code; they are binding for
people and agents alike.

## Change files

All crates share one version and one `CHANGELOG.md`. The changelog is not
edited by hand: each PR describes its own change in a file under
`.changeset/`, and the release turns the pending files into the next version
and its changelog entry. [knope](https://knope.tech) does both.

Install knope once (`cargo install knope --locked`, or `cargo binstall
knope`), then, in a PR that changes any crate:

```sh
knope document-change
```

It asks for the kind of change and a one-line summary, and writes
`.changeset/<summary>.md`. Add more detail under the heading if a user needs
it, and commit the file with the PR. A file looks like this:

```md
---
default: minor
---

# Polynomial factoring over Q

`UniqueFactorizationDomain::factor` for `PolynomialRing<Q>`, by Hensel
lifting at a good prime.
```

Pick the kind by what a user of the crates sees:

| Kind | Use for | Bump while 0.x |
| --- | --- | --- |
| `major` | A public item removed, renamed, or changed in a way that breaks callers | 0.1.0 to 0.2.0 |
| `minor` | New public API or new capability | 0.1.0 to 0.1.1 |
| `patch` | A bug fix with no API change | 0.1.0 to 0.1.1 |

Write the summary for someone reading the changelog, not the diff: what they
can now do, or what changed for them. One PR may carry several files if it
makes several unrelated changes.

CI (`Changeset` workflow) fails a PR that touches `crates/` or the root
`Cargo.toml` without adding a change file. PRs that only change docs, CI or
tooling pass without one. For a crate change that should not appear in the
changelog (an internal refactor, test-only changes, a release PR), add the
`no changeset` label instead.

## Compatibility

The crates are split in two tiers, and the table in the README says which is
which.

- **Stable** (`eqn-parser`, `eqn-macros`, `eqn-core`, `eqn-algebra`,
  `eqn-poly`): the public API breaks only in a release that bumps the 0.x
  minor version (0.1 to 0.2). A PR that breaks it adds a `major` change file
  and says in it what callers must change.
- **Experimental** (`eqn-analysis`, `eqn-diffgeom`, `eqn-clifford`,
  `eqn-physics`): the API may break in any release. Use `major` for the
  change file all the same when callers must change, because the changelog
  is how they find out.

CI enforces the stable tier. The `semver` job in `ci.yml` runs
`scripts/check-semver.sh pr <base>`, which compares the stable crates with
the base branch using [cargo-semver-checks](https://github.com/obi1kenobi/cargo-semver-checks)
and fails on an incompatible change unless the PR adds a `major` change file.
Run it before pushing:

```sh
cargo install cargo-semver-checks --locked
scripts/check-semver.sh pr origin/main
```

Moving a stable crate to the experimental list, or the reverse, changes the
`stable` array in that script, the README and this section together.

The release repeats the check against the previous tag
(`scripts/check-semver.sh release v0.1.1`). There the tool reads the version
bump itself, so a break passes in 0.1.1 to 0.2.0 and fails in 0.2.0 to 0.2.1.

## Dependencies

`deny.toml` sets the policy: no RustSec advisory, no yanked crate, only
permissive licenses, and crates.io as the only source. The `Deny` workflow
runs `cargo deny check` on every PR that touches a manifest or lockfile and
every Monday, since an advisory can land against an unchanged dependency.
The advisory check does not block a PR (it is not the PR's fault), but a
failure on `main` or on the weekly run is worth a look the same day.
Dependabot opens one grouped PR a week for Cargo and one for GitHub Actions;
merge it once CI is green. To allow a new license or ignore an advisory,
edit `deny.toml` and give the reason beside the entry.

## Releasing

Releases are cut by the maintainer; never publish without their go-ahead.

1. On a branch, run `knope prepare-release`. It bumps
   `workspace.package.version` and every `eqn-*` entry in
   `[workspace.dependencies]`, refreshes `Cargo.lock`, writes the
   `CHANGELOG.md` entry, deletes the consumed change files, and stages it
   all. For the first release use `knope prepare-release --override-version
   0.1.0`, since the manifests already say 0.1.0. Preview with `--dry-run`.
2. Commit as `Release: vX.Y.Z`, open a PR with the `no changeset` label,
   and merge it.
3. Tag the merge commit `vX.Y.Z` and push the tag. The `Release` workflow
   (`.github/workflows/release.yml`) checks that the tag matches the
   workspace version, runs the tests and `cargo publish --workspace
   --dry-run`, then, in the `release` environment that holds
   `CARGO_REGISTRY_TOKEN`, publishes every crate in dependency order and
   creates the GitHub release from the changelog entry.
4. If publishing stops partway, the crates already published stay
   published. Publish the rest by hand in dependency order: `eqn-parser`,
   `eqn-macros`, `eqn-core`, `eqn-algebra`, `eqn-poly`, `eqn-analysis`,
   `eqn-diffgeom`, then the `eqn` facade.
