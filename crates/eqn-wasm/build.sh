#!/usr/bin/env bash
# Builds the WebAssembly package: `crates/eqn-wasm/build.sh [web|nodejs]` writes
# `target/eqn-wasm/<target>/`. Needs the wasm32-unknown-unknown target and a
# wasm-bindgen CLI of the same version as the `wasm-bindgen` crate
# (`cargo install wasm-bindgen-cli --version <that version>`). The size profile
# is set through the environment so the workspace profiles stay untouched.
set -euo pipefail

target="${1:-web}"
root="$(cd "$(dirname "$0")/../.." && pwd)"
export CARGO_PROFILE_RELEASE_LTO=true
export CARGO_PROFILE_RELEASE_CODEGEN_UNITS=1
export CARGO_PROFILE_RELEASE_PANIC=abort
export CARGO_PROFILE_RELEASE_OPT_LEVEL="${EQN_WASM_OPT_LEVEL:-s}"
export CARGO_PROFILE_RELEASE_STRIP=debuginfo

cd "$root"
cargo build -p eqn-wasm --target wasm32-unknown-unknown --release
wasm-bindgen --target "$target" --remove-name-section --remove-producers-section --out-dir "target/eqn-wasm/$target" \
  target/wasm32-unknown-unknown/release/eqn_wasm.wasm
ls -l "target/eqn-wasm/$target"
