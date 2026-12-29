#!/usr/bin/env bash
# Installs the tarball that `pack.sh --tarball` wrote into a scratch project
# and runs it from ESM and CommonJS, the way a user would.
set -euo pipefail

root="$(cd "$(dirname "$0")/../../.." && pwd)"
tarball="$(ls "$root"/target/eqn-wasm/eqn-wasm-*.tgz | head -1)"
scratch="$(mktemp -d)"
trap 'rm -rf "$scratch"' EXIT

cd "$scratch"
npm init -y >/dev/null
npm install --silent "$tarball"

cat > esm.mjs <<'JS'
import assert from "node:assert/strict";
import { Z, Q } from "eqn-wasm";

assert.equal(Z.poly("x^4 - 5*x^2 + 4").factor().toString(), "(x + 1)*(x + 2)*(x - 1)*(x - 2)");
assert.equal(Z.solve("4*x^2 = 1", "x").roots.length, 0);
assert.deepEqual(Q.solve("4*x^2 = 1", "x").roots.sort(), ["-1/2", "1/2"]);
assert.equal(Q.poly("1/2*x + 1").mul(Q.poly("2*x + 4")).toString(), "x^2 + 4*x + 4");
assert.throws(() => Z.poly("x^^"), /expected an expression/);
JS

cat > cjs.cjs <<'JS'
const assert = require("node:assert/strict");
const { Z } = require("eqn-wasm");

assert.equal(Z.poly("x^2 - y^2").gcd(Z.poly("x^2 + 2*x*y + y^2")).toString(), "x + y");
JS

node esm.mjs
node cjs.cjs
echo "eqn-wasm package works from ESM and CommonJS"
