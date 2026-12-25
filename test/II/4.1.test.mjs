import test from 'node:test';
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import vm from 'node:vm';

const ctx = { window: {}, document: { querySelectorAll: () => [], addEventListener() {} }, console, structuredClone };
vm.createContext(ctx);
for (const f of ['widgets.js', 'widgets/II/4.1.js']) vm.runInContext(readFileSync(new URL(`../../src/${f}`, import.meta.url), 'utf8'), ctx);
const L = ctx.window.CatsLogic4_1, plain = x => JSON.parse(JSON.stringify(x));

test('the small categories satisfy the category laws', () => {
  for (const n of Object.keys(L.HOMS)) assert.equal(L.cat(n).lawErrors().join(), '', n);
});

test('every hom-functor respects identities and composition', () => {
  for (const n of Object.keys(L.HOMS)) {
    const c = L.cat(n), at = (a, f) => Object.fromEntries(plain(L.homMap(n, a, f).pairs));
    for (const [a] of L.HOMS[n].objects) for (const f of c.arrows) {
      if (f.identity) for (const [u, v] of L.homMap(n, a, f.name).pairs) assert.equal(u, v);
      for (const g of c.arrows.filter(h => h.from === f.to)) {
        const F = at(a, f.name), G = at(a, g.name), GF = at(a, c.comp(g.name, f.name));
        for (const u of Object.keys(GF)) assert.equal(GF[u], G[F[u]]);
      }
    }
  }
});

test('hom-sets by hand', () => {
  assert.deepEqual(plain(L.homMap('Two ways into x', 'a', 'f')), { from: 'x', to: 'y', source: ['p', 'q'], target: ['fp', 'fq', 'r'], pairs: [['p', 'fp'], ['q', 'fq']], glued: [], missed: ['r'] });
  assert.deepEqual(plain(L.homMap('f glues them together', 'a', 'f').glued), ['k']);
  assert.deepEqual(plain(L.hom('The order 1 ≤ 2 ≤ 3', '2', '1')), []);
  assert.deepEqual(plain(L.homMap('The button', '•', 's').pairs), [['id•', 's'], ['s', 'id•']]);
});

test('index of tabulate gives f, and negative keys never arrive', () => {
  for (const r of Object.keys(L.RULES)) for (let k = 0; k < 6; k++) {
    const w = L.walk(r, k);
    assert.equal(w.rows.length, k + 1);
    assert.equal(w.rows.at(-1).key, 0);
    assert.equal(w.answer, L.RULES[r].at(k));
  }
  assert.equal(L.walk('square', -1).ends, false);
  assert.deepEqual(plain(L.walk('square', -1).rows.map(r => r.key)), [-1, -2, -3, -4]);
});

test('costs', () => {
  assert.deepEqual(plain(L.costs(6, [0, 3, 3])), { direct: 3, table: 6, lazy: 2 });
  for (const asked of [[], [1], [1, 1, 1, 1, 1, 1, 1], [0, 1, 2, 3, 4, 5, 0]]) { const c = L.costs(6, asked); assert.ok(c.lazy <= Math.min(c.direct, c.table)); }
});

test('the only number of keys that counting allows is the logarithm', () => {
  for (const [k, F] of Object.entries(L.FUNCTORS)) assert.deepEqual(plain(L.possible(k)), F.log === null ? [] : [F.log], k);
});

// Unordered pairs counted by brute force, and functions from r keys to n values counted by listing them.
test('counts', () => {
  for (const n of [0, 1, 2, 3, 4]) {
    const s = new Set();
    for (let i = 0; i < n; i++) for (let j = 0; j < n; j++) s.add([i, j].sort().join());
    assert.equal(L.FUNCTORS['unordered pairs'].count(n), s.size);
    for (const r of [0, 1, 2, 3]) assert.equal(L.power(n, r), [...ctx.window.CatsLogic.functions(r, n)].length);
  }
});
