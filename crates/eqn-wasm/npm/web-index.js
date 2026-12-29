// Browser entry: starts the module once, so `import { Z, Q } from "eqn-wasm"`
// works as it does in Node. Needs top-level await, which every bundler and
// browser that runs WebAssembly modules supports.
import init, { Z, Q, ZPoly, QPoly, Solutions } from "./eqn_wasm.js";

await init();

export { Z, Q, ZPoly, QPoly, Solutions };
