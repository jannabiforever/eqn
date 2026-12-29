// node bench.js <dir with eqn_wasm.js from `build.sh nodejs`>
const dir = require('path').resolve(process.argv[2]);
const cases = require('./cases.json');
const t0 = performance.now();
const m = require(dir + '/eqn_wasm.js');
const load = performance.now() - t0;
console.log('load+instantiate ms', load.toFixed(1));
for (const c of cases) {
  const S = m[c.ring];
  let best = Infinity;
  for (let i = 0; i < 5; i++) {
    const s = performance.now();
    if (c.op === 'solve') { S.solve(c.a, c.b).free?.(); }
    else {
      const a = S.poly(c.a);
      let r;
      if (c.op === 'factor') r = a.factor();
      else if (c.op === 'expand') r = a.expand();
      else { const b = S.poly(c.b); r = c.op === 'gcd' ? a.gcd(b) : a.mul(b); b.free(); }
      r.free(); a.free();
    }
    best = Math.min(best, performance.now() - s);
  }
  console.log(c.name, best.toFixed(3));
}
