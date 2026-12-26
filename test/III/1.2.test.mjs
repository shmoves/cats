import test from 'node:test';
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import vm from 'node:vm';

const ctx = { window: {}, document: { querySelectorAll: () => [], addEventListener() {} }, console, structuredClone };
for (const f of ['../../src/strings.js', '../../src/widgets.js', '../../src/widgets/III/1.2.js']) vm.runInNewContext(readFileSync(new URL(f, import.meta.url), 'utf8'), ctx);
const L = ctx.window.CatsLogicIII1_2, { functions } = ctx.window.CatsLogic;
const plain = x => JSON.parse(JSON.stringify(x));

test('tuples and natural families: the counts in the text', () => {
  const got = Object.fromEntries(Object.keys(L.SIGNATURES).map(s => { const c = L.count(s); return [s, [c.total, c.natural.length]]; }));
  assert.deepEqual(got, { id: [4, 1], pair: [16, 2], some: [18, 2], get: [8, 0], copy: [16, 1], look: [162, 3] });
});

test('the four listed arrows decide naturality for all functions between the two types', () => {
  const all = [0, 1].flatMap(from => [0, 1].flatMap(to => [...functions(from + 1, to + 1)].map(f => ({ name: '', from, to, f: [...f] }))));
  assert.equal(all.length, 1 + 2 + 1 + 4);
  for (const s of Object.keys(L.SIGNATURES)) for (const t of L.tuples(s))
    assert.equal(L.broken(s, t).length === 0, L.broken(s, t, all).length === 0);
});

test('Kan extensions between orders have their universal property', () => {
  const TOP = 2, N = 4;
  const monotone = [...functions(N, TOP + 1)].filter(g => !L.falls([...g]));
  for (const code of functions(N, TOP + 2)) {
    const d = [...code].map(v => (v === TOP + 1 ? null : v));
    if (L.falls(d)) continue;
    const lo = d.map((_, a) => L.lan(d, a)), hi = d.map((_, a) => L.ran(d, a, TOP));
    assert.equal(L.falls(lo), null); assert.equal(L.falls(hi), null);
    d.forEach((v, i) => { if (v !== null) { assert.equal(lo[i], v); assert.equal(hi[i], v); } });
    for (const g of monotone) {
      assert.equal(d.every((v, i) => v === null || g[i] <= v), g.every((v, a) => v <= hi[a]));
      assert.equal(d.every((v, i) => v === null || v <= g[i]), g.every((v, a) => lo[a] <= v));
    }
  }
});

test('clubs over two days: 54 sub-objects, 16 of them with answers that do not change', () => {
  let good = 0, steady = 0;
  for (const m of functions(7, 2)) {
    const r = L.ask([0, 1, 2], [...m].slice(0, 3), [...m].slice(3));
    if (r.bad.length) continue;
    good++; if (!r.when.includes('later')) steady++;
  }
  assert.equal(good, 54); assert.equal(steady, 16);
});

test('closing a table gives an enriched category, and the best one', () => {
  const vals = { yesno: [false, true], minutes: [0, 5, 20, L.INF], load: [0, 3, 12, L.INF] };
  for (const [k, vs] of Object.entries(vals)) {
    const v = L.V[k];
    for (const f of functions(6, vs.length)) {
      const e = [...f].map(i => vs[i]), u = v.unit, w = [[u, e[0], e[1]], [e[2], u, e[3]], [e[4], e[5], u]];
      const c = L.close(k, w), r = L.check(k, c);
      assert.equal(r.ids.length + r.comps.length, 0);
      // In a table that is already enriched nothing changes.
      const own = L.check(k, w);
      assert.equal(own.ids.length + own.comps.length === 0, JSON.stringify(plain(c)) === JSON.stringify(w));
      // Every entry is one of the simple routes.
      for (let a = 0; a < 3; a++) for (let b = 0; b < 3; b++) if (a !== b) { const s = 3 - a - b; assert.equal(c[a][b], v.better(w[a][b], v.tensor(w[s][b], w[a][s]))); }
    }
  }
});

test('order axioms of the three value orders', () => {
  const vals = { yesno: [false, true], minutes: [0, 5, 20, L.INF], load: [0, 3, 12, L.INF] };
  for (const [k, vs] of Object.entries(vals)) { const v = L.V[k]; for (const x of vs) { assert.ok(v.arrow(x, x)); assert.equal(v.tensor(x, v.unit), x); assert.equal(v.better(x, v.none), x); for (const y of vs) assert.equal(v.arrow(x, y), v.better(x, y) === y); } }
});
