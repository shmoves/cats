import test from 'node:test';
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import vm from 'node:vm';

const ctx = { window: {}, document: { querySelectorAll: () => [], addEventListener() {} }, console, structuredClone };
vm.createContext(ctx);
for (const f of ['widgets.js', 'widgets/II/7.2.js']) vm.runInContext(readFileSync(new URL(`../../src/${f}`, import.meta.url), 'utf8'), ctx);
const L = ctx.window.CatsLogicII7_2, plain = x => JSON.parse(JSON.stringify(x));
const dup = id => L.DUPS.find(d => d.id === id).dup;

test('which candidates for δ on lists satisfy which law', () => {
  const got = Object.fromEntries(L.DUPS.map(d => [d.id, ['outside', 'inside', 'square'].map(k => !L.failure(k, d.dup, 8))]));
  assert.deepEqual(got, {
    tails: [true, true, true], round: [true, true, true], pairs: [true, true, false],
    repeat: [true, false, true], single: [false, true, true], wrap: [true, false, true],
  });
  assert.deepEqual(plain(L.failure('square', dup('pairs'))), [1, 2, 3, 4]);
});

test('values quoted in the text', () => {
  assert.equal(L.show(dup('tails')([1, 2, 3])), '[[1, 2, 3], [2, 3], [3]]');
  assert.equal(L.show(dup('tails')(dup('tails')([1, 2, 3]))), '[[[1, 2, 3], [2, 3], [3]], [[2, 3], [3]], [[3]]]');
  assert.equal(L.show(dup('round')([1, 2, 3])), '[[1, 2, 3], [2, 3, 1], [3, 1, 2]]');
});

test('a two-element set is a comonoid in one way', () => {
  assert.deepEqual(plain(L.splitCount()), { total: 16, left: 4, right: 4, coassoc: 7, all: 1 });
  assert.deepEqual(plain(L.splitOk([0, 1], [0, 1])), { left: true, right: true, coassoc: true });
});

test('stores: one good duplicate, two broken ones', () => {
  const all = id => [0, 1, 2, 3].map(s => plain(L.storeOk(L.STORE_DUPS.find(d => d.id === id).dup, { u: [12, 15, 9, 11], s })));
  assert.ok(all('good').every(o => o.outside && o.inside && o.square));
  assert.ok(all('copy').every(o => o.outside && !o.inside && o.square));
  assert.deepEqual(all('reset').map(o => o.outside), [true, false, false, false]);
  assert.deepEqual(all('reset').map(o => o.inside), [true, false, false, false]);
  assert.ok(all('reset').every(o => !o.square));
});

test('extend is one simultaneous step', () => {
  const rule = id => L.RULES.find(r => r.id === id).f, start = { u: [9, 0, 2, 4, 1], s: 1 };
  assert.deepEqual(plain(L.extend(rule('max'), start).u), [9, 9, 4, 4, 4]);
  for (const [i, ts] of L.ROADS.entries()) for (const t of ts) assert.ok(L.ROADS[t].includes(i));
  // extend g after extend f is extend (g after extend f)
  for (const f of L.RULES) for (const g of L.RULES)
    assert.deepEqual(plain(L.extend(g.f, L.extend(f.f, start))), plain(L.extend(w => g.f(L.extend(f.f, w)), start)));
});

test('Life on a board with walls', () => {
  const step = u => L.extend(L.life, { u, s: 0 }).u, B = L.BOARDS, sum = u => u.reduce((x, y) => x + y);
  assert.deepEqual(plain(step(step(B['three in the middle']))), plain(B['three in the middle']));
  assert.equal(sum(step(B['three at the wall'])), 2);
  assert.equal(sum(step(step(B['three at the wall']))), 0);
  assert.deepEqual(plain(step(B['a square'])), plain(B['a square']));
  assert.deepEqual([0, 1, 6].map(p => L.touching(p).length), [3, 5, 8]);
  let u = B['a glider']; for (let i = 0; i < 4; i++) u = step(u);
  assert.deepEqual(plain(u), Array.from({ length: 25 }, (_, i) => ([7, 13, 16, 17, 18].includes(i) ? 1 : 0)));
});
