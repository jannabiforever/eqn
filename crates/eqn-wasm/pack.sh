#!/usr/bin/env bash
# Assembles the npm package in `target/eqn-wasm/package/` and, with `--tarball`,
# runs `npm pack` on it. Nothing is published: `npm publish` is a separate,
# explicit step. Needs what build.sh needs, plus npm.
set -euo pipefail

here="$(cd "$(dirname "$0")" && pwd)"
root="$(cd "$here/../.." && pwd)"
out="$root/target/eqn-wasm/package"

"$here/build.sh" web >/dev/null
"$here/build.sh" nodejs >/dev/null

rm -rf "$out"
mkdir -p "$out"
cp -r "$root/target/eqn-wasm/web" "$out/web"
cp -r "$root/target/eqn-wasm/nodejs" "$out/node"
cp "$here/npm/web-index.js" "$out/web/index.js"
printf '{ "type": "module" }\n' > "$out/web/package.json"
printf '{ "type": "commonjs" }\n' > "$out/node/package.json"
rm -f "$out"/web/.gitignore "$out"/node/.gitignore
cp "$root/LICENSE" "$out/LICENSE"
cp "$here/README.md" "$out/README.md"

version="$(sed -n 's/^version = "\(.*\)"$/\1/p' "$root/Cargo.toml" | head -1)"
sed "s/\"version\": \"0.0.0\"/\"version\": \"$version\"/" "$here/npm/package.json" > "$out/package.json"

if [ "${1:-}" = "--tarball" ]; then
  (cd "$out" && npm pack --pack-destination "$root/target/eqn-wasm")
fi
