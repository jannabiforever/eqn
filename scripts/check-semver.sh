#!/usr/bin/env bash
# Check the public API of the stable crates against an earlier revision with
# cargo-semver-checks, so that a breaking change is made on purpose.
#
# Stable crates promise no breaking change except in a release that bumps the
# 0.x minor version (0.1 to 0.2), and a PR declares such a change with a
# `major` change file under `.changeset/`. Experimental crates carry no such
# promise and are not checked; the list is the `stable` array below and the
# table in README.md ("Crates") says the same.
#
# Usage:
#   scripts/check-semver.sh pr BASE_REV
#       A pull request against BASE_REV. Fails if a stable crate breaks its
#       API and the PR adds no `major` change file. With one, the PR has
#       declared the break, so the check is skipped.
#   scripts/check-semver.sh release BASE_REV
#       A release against BASE_REV (the previous tag). The release type is
#       read from the version bump: 0.1.1 to 0.2.0 allows breaking changes,
#       0.2.0 to 0.2.1 does not.
#
# Needs cargo-semver-checks and a stable toolchain, and BASE_REV in the local
# git history (`fetch-depth: 0` in CI).
set -euo pipefail

stable=(eqn-parser eqn-macros eqn-core eqn-algebra eqn-poly)

mode=${1:?usage: check-semver.sh pr|release BASE_REV}
base=${2:?usage: check-semver.sh pr|release BASE_REV}
root=$(cd "$(dirname "$0")/.." && pwd)
cd "$root"

args=()
for crate in "${stable[@]}"; do
    # A crate that is new since BASE_REV has no baseline to compare with.
    if git cat-file -e "$base:crates/$crate/Cargo.toml" 2> /dev/null; then
        args+=(--package "$crate")
    else
        echo "note: $crate does not exist at $base, skipping it"
    fi
done

case "$mode" in
    pr)
        declared=$(git diff --name-only --diff-filter=AM "$base"...HEAD -- '.changeset/*.md' |
            xargs -r grep -l -E '^default: major$' || true)
        if [ -n "$declared" ]; then
            echo "This change declares a breaking change, so the API check is skipped:"
            echo "$declared"
            exit 0
        fi
        # `minor` is the release type of an additive change: everything that
        # needs a major bump fails.
        release=(--release-type minor)
        ;;
    release)
        release=()
        ;;
    *)
        echo "unknown mode: $mode" >&2
        exit 2
        ;;
esac

if ! cargo semver-checks --baseline-rev "$base" "${args[@]}" ${release[@]+"${release[@]}"}; then
    if [ "$mode" = pr ]; then
        cat << 'MSG'

A stable crate broke its public API. If the break is intended, run
`knope document-change`, choose `major`, and describe what callers must
change. If it is not, restore the API. See "Compatibility" in CONTRIBUTING.md.
MSG
    fi
    exit 1
fi
