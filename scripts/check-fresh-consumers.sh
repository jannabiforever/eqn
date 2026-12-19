#!/usr/bin/env bash
# Build every published crate the way a new user gets it: as the only
# dependency of a fresh project, outside this workspace, with no Cargo.lock.
#
# The workspace build cannot catch a crate that forgets to enable a feature
# it needs. Cargo unifies features across everything it builds and the
# workspace lockfile pins old versions, so another dependency can switch the
# feature on by accident. eqn 0.1.0 shipped that way: eqn-macros needed
# syn's "full" feature, which only derive-where 1.6.1 (pinned in our
# Cargo.lock) happened to enable. Users resolved derive-where 1.7.0 and the
# build failed.
#
# Usage: scripts/check-fresh-consumers.sh [crate...]   (default: every crate)
set -euo pipefail

root=$(cd "$(dirname "$0")/.." && pwd)
crates=("$@")
if [ ${#crates[@]} -eq 0 ]; then
    crates=(eqn-parser eqn-macros eqn-core eqn-algebra eqn-poly eqn-analysis eqn-clifford eqn-diffgeom eqn)
fi

work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
# One target dir for all consumers: each resolves features on its own, and
# artifacts built with the same features are reused.
export CARGO_TARGET_DIR="$work/target"

for crate in "${crates[@]}"; do
    echo "::group::fresh consumer of $crate"
    dir="$work/consumer-$crate"
    mkdir -p "$dir/src"
    cat > "$dir/Cargo.toml" <<EOF
[package]
name = "consumer-of-$crate"
version = "0.0.0"
edition = "2024"
publish = false

[dependencies]
$crate = { path = "$root/crates/$crate" }

[workspace]
EOF
    echo "use ${crate//-/_} as _; fn main() {}" > "$dir/src/main.rs"
    cargo build --manifest-path "$dir/Cargo.toml"
    echo "::endgroup::"
done
