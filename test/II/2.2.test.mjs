import test from 'node:test';
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import vm from 'node:vm';

const ctx = { window: {}, document: { querySelectorAll: () => [], addEventListener() {} }, console, structuredClone };
vm.createContext(ctx);
for (const f of ['widgets.js', 'widgets/II/2.2.js']) vm.runInContext(readFileSync(new URL(`../../src/${f}`, import.meta.url), 'utf8'), ctx);
const L = ctx.window.CatsLogic2_2, { functions } = ctx.window.CatsLogic, plain = x => JSON.parse(JSON.stringify(x));

test('natural and bijective are independent', () => {
  const natural = fam => { for (let n = 0; n <= 3; n++) for (let k = 0; k <= 3; k++) { const c = L.census(fam, n, k); if (c.all !== c.good) return false; } return true; };
  const bij = fam => [0, 1, 2, 3].every(n => L.bijective(fam, n));
  assert.deepEqual(Object.fromEntries(Object.keys(L.FAMILIES).map(k => [k, [natural(k), bij(k)]])), {
    honest: [true, true], swapped: [true, true], allRed: [true, false], two: [false, true], three: [false, false] });
});

test('the counts shown in the chase', () => {
  const c = k => plain(L.census(k));
  assert.deepEqual([c('honest'), c('two'), c('three')], [{ all: 576, good: 576 }, { all: 576, good: 0 }, { all: 576, good: 192 }]);
});

test('the example of the text', () => {
  const r = plain(L.chase('honest', [0, 3, 2], [2, 0]));
  assert.deepEqual(r.v, [2, 0]);
  assert.deepEqual(r.mu, [[0, 0], [1, 1], [1, 0]]);
  assert.deepEqual(r.viaCone, [[1, 0], [0, 0]]);
  assert.ok(r.commutes);
  assert.ok(!L.chase('two', [0, 3, 2], [2, 0]).commutes);
});

test('natural families are cones on the shirts: 256, and 24 of them bijective', () => {
  let all = 0, iso = 0;
  for (const p of functions(4, 2)) for (const q of functions(4, 2)) { all++; iso += new Set(p.map((x, i) => `${x}${q[i]}`)).size === 4; }
  assert.deepEqual([all, iso], [256, 24]);
});

test('Cantor numbering is a bijection and never natural for f > 0', () => {
  const seen = new Set();
  for (let n = 0; n < 500; n++) { const [a, b] = L.pairOf(n); assert.equal(L.number(a, b), n); seen.add(`${a},${b}`); }
  assert.equal(seen.size, 500);
  for (let n = 0; n < 200; n++) { assert.ok(L.numbering(n, 0).ok); for (let k = 1; k < 5; k++) assert.ok(!L.numbering(n, k).ok); }
  assert.deepEqual([4, 5, 12].map(n => plain(L.pairOf(n))), [[1, 1], [0, 2], [2, 2]]);
});

test('classes of remainders', () => {
  const v = (N, ...m) => { const r = L.classes(N, m); return [r.jointlyMono, r.all]; };
  assert.deepEqual(v(12, 3, 4), [true, true]);
  assert.deepEqual(v(6, 2, 3), [true, true]);
  assert.deepEqual(v(6, 6), [true, true]);
  assert.deepEqual(v(12, 4, 6), [true, false]);
  assert.deepEqual(v(12, 2, 3), [false, true]);
  assert.deepEqual(v(12, 2, 4), [false, false]);
  assert.deepEqual(v(12), [false, true]);
  for (const N of L.APEXES) for (let s = 0; s < 16; s++) {
    const m = L.MODS.filter((_, i) => s >> i & 1), r = L.classes(N, m);
    assert.equal(L.missing(N, m) === null, r.all);
    assert.equal(r.list.reduce((t, c) => t + c.xs.length, 0), N);
  }
});
