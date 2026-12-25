import test from 'node:test';
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import vm from 'node:vm';

const ctx = { window: {}, document: { querySelectorAll: () => [], addEventListener() {} }, console, structuredClone };
vm.createContext(ctx);
for (const f of ['widgets.js', 'widgets/II/5.2.js']) vm.runInContext(readFileSync(new URL(`../../src/${f}`, import.meta.url), 'utf8'), ctx);
const L = ctx.window.CatsLogic5_2, plain = x => JSON.parse(JSON.stringify(x));
const range = n => Array.from({ length: n + 1 }, (_, i) => i);

test('which pairs answer both questions alike', () => {
  const count = Object.fromEntries(Object.entries(L.PAIRS).map(([k, p]) => [k, L.clashes(p).length > 0]));
  assert.deepEqual(count, { 'Rolls and coins': false, 'Double, halve down': false, 'Halve up, double': false, 'Rounding the wrong way': true, 'A price with a fee': false });
  assert.deepEqual(plain(L.clashes(L.PAIRS['Rounding the wrong way'])[0]), [1, 1]);
  assert.equal(L.PAIRS['A price with a fee'].r(0), null);
});

test('R is found by search, and round trips go one way', () => {
  for (const k of ['Rolls and coins', 'Double, halve down', 'Halve up, double']) {
    const p = L.PAIRS[k];
    for (const c of range(20)) assert.equal(p.r(c), Math.max(...range(60).filter(d => p.l(d) <= c)), `${k} ${c}`);
    for (const d of range(20)) assert.equal(p.l(d), Math.min(...range(60).filter(c => d <= p.r(c))), `${k} ${d}`);
    for (const n of range(20)) {
      const t = L.trips(p, n, n);
      assert.ok(t.unit && t.counit);
      assert.equal(p.l(p.r(p.l(n))), p.l(n));
      assert.equal(p.r(p.l(p.r(n))), p.r(n));
    }
  }
});

test('numbers quoted in the text', () => {
  const p = L.PAIRS['Rolls and coins'];
  assert.deepEqual(range(8).map(p.l), [0, 3, 3, 3, 3, 6, 6, 6, 6]);
  assert.deepEqual(range(8).map(p.r), [0, 0, 0, 4, 4, 4, 8, 8, 8]);
  assert.deepEqual(plain(L.trips(p, 5, 7)), { ld: 6, rld: 8, rc: 8, lrc: 6, unit: true, counit: true });
  assert.equal(L.trips(L.PAIRS['Rounding the wrong way'], 1, 1).counit, false);
});

test('only one of the four pairs satisfies the triangles', () => {
  const good = [];
  for (const e of Object.keys(L.ETA)) for (const p of Object.keys(L.EPS)) {
    const l = L.LEFT.every(m => L.leftTriangle(e, p, m).ok), r = L.RIGHT.every(x => L.rightTriangle(e, p, x).ok);
    assert.equal(l, r);
    if (l) good.push(`${e},${p}`);
  }
  assert.deepEqual(good, ['some,default']);
  assert.deepEqual(plain(L.leftTriangle('some', 'default', { v: 'a' })), { start: 'some a', mid: 'some (some a)', end: 'some a', ok: true });
  assert.deepEqual(plain(L.leftTriangle('none', 'default', { v: 'a' })), { start: 'some a', mid: 'some none', end: 'none', ok: false });
});

test('bijective is not yet natural', () => {
  for (const r of Object.keys(L.RULES)) assert.ok(L.bijective(r));
  const b = Object.fromEntries(Object.keys(L.RULES).map(r => { const x = L.breaks(r); return [r, [new Set(x.target.map(q => q[0])).size, new Set(x.source.map(q => q[0])).size]]; }));
  assert.deepEqual(b, { phi: [0, 0], right: [1, 0], left: [0, 3] });
});
