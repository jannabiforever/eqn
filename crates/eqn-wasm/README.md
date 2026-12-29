# eqn-wasm

Experimental, not published to npm yet. A thin WebAssembly binding over eqn with the
structure chosen first: `Z.poly("x^2 - 1")` and `Q.poly("x^2 - 1")` are
different objects, and `Z.solve("4*x^2 = 1", "x")` has no roots where
`Q.solve` has two.

```js
import init, { Z, Q } from "./pkg/eqn_wasm.js";
await init();

Z.poly("x^4 - 5*x^2 + 4").factor().toString(); // (x + 1)*(x + 2)*(x - 1)*(x - 2)
Z.poly("x^2 - y^2").gcd(Z.poly("x^2 + 2*x*y + y^2")).toString(); // x + y
Q.solve("4*x^2 = 1", "x").toString(); // {-1/2, 1/2}
Q.poly("1/2*x^2 + 1").latex();
```

Each polynomial has `toString`, `latex`, `expand`, `collect(symbol)`, `factor`,
`gcd`, `add`, `sub`, `mul` and `equals`. A parse error is thrown as a JS
`Error`. A Rust panic surfaces as a `RuntimeError: unreachable`.

## npm package

`crates/eqn-wasm/pack.sh --tarball` assembles the package in
`target/eqn-wasm/package/` and runs `npm pack` on it, and
`crates/eqn-wasm/npm/smoke.sh` installs the tarball into a scratch project and
runs it from ESM and CommonJS (CI does both). Nothing is published; `npm
publish` is a separate step for the maintainer.

The package is named `eqn-wasm` and carries the workspace version. It has two
builds behind one `exports` map: Node gets the CommonJS build (`node/`), which
starts synchronously, and everything else gets the ES module build (`web/`),
whose entry `index.js` awaits the module start itself, so
`import { Z, Q } from "eqn-wasm"` is the same line in both. Size: about
500 kB for the tarball, with both builds of the wasm.

## Build

```sh
rustup target add wasm32-unknown-unknown
cargo install wasm-bindgen-cli --version 0.2.131   # same as the wasm-bindgen crate
crates/eqn-wasm/build.sh web      # or nodejs; output in target/eqn-wasm/<target>/
```

`demo/index.html` is a page over the `web` output (copy the output to
`demo/pkg/` and serve the folder). `bench/` holds the cases, `bench.js` for
Node, `bench.html` for a browser, `sym.py` for SymPy and `examples/bench.rs`
for native.

## Measured (2026-12-29, 4-core container, best of 5)

Size, `opt-level = s` + LTO + `panic = abort`: 1.03 MB wasm, 248 KB gzip.
`EQN_WASM_OPT_LEVEL=3`: 1.70 MB, 374 KB gzip. `wasm-opt -Oz` on top changes
nothing worth having.

Milliseconds per call, parse and print included:

| case                       | native | wasm opt3 (Node) | wasm opt3 (Chrome 159) | wasm opt-s (Node) | SymPy 1.14 |
| -------------------------- | -----: | ---------------: | ---------------------: | ----------------: | ---------: |
| factor Z, deg 18           |   14.7 |             32.5 |                   30.6 |              39.0 |        8.0 |
| factor Q, deg 18           |   12.9 |             27.3 |                   25.9 |              33.5 |        7.1 |
| factor Z, bivariate        |   17.3 |             34.6 |                   31.0 |              44.9 |       10.2 |
| gcd Z, deg 16              |   0.26 |             0.58 |                    0.8 |              0.88 |        3.0 |
| mul Z, deg 100, 62-bit     |   10.3 |             19.7 |                   15.7 |              35.4 |       13.6 |
| expand (x+y+z+1)^12        |    2.5 |              4.2 |                    3.9 |               7.6 |       23.5 |
| solve Q, quartic           |   0.26 |             0.66 |                    0.6 |              0.84 |        1.2 |
| instantiate the module     |        |             6-20 |                   14-21 |               9.2 |            |

Wasm runs at about 2x native with `opt-level = 3` and 2.5-3x with `s`. Factoring
is about 4x slower than SymPy's pure-Python path, so the browser demo is for
small inputs.

## Known gaps

- A rational coefficient is a quotient of two numerals: `Q.poly("1/2*x + 1")`.
  `x/2` is an error, since a ring has no inverses; write `1/2*x`.
- Only `Z` and `Q`; `F_p` needs a table over the const generic prime.
- No `console_error_panic_hook`: panics have no message.
