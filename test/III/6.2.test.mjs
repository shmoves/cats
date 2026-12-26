import test from 'node:test';
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import vm from 'node:vm';

const ctx = { window: {}, document: { querySelectorAll: () => [], addEventListener() {} }, console, structuredClone };
vm.createContext(ctx);
for (const f of ['widgets.js', 'widgets/III/6.2.js']) vm.runInContext(readFileSync(new URL(`../../src/${f}`, import.meta.url), 'utf8'), ctx);
const L = ctx.window.CatsLogic6_2, plain = x => JSON.parse(JSON.stringify(x));
const sizes = (road, on) => { const F = L.families(road, on); return [F.all.length, F.naive.length, F.end.length]; };
const three = ['red', 'blue', 'green'], five = [...three, 'white', 'grey'];

test('round trips: the numbers in the text', () => {
  assert.deepEqual([[0, 0], [0, 1], [1, 0], [1, 1]].map(([c, d]) => L.journeys('one', three, c, d).length), [2, 3, 2, 2]);
  assert.deepEqual(sizes('one', three), [4, 4, 2]);
  assert.deepEqual(plain(L.families('one', three).end), [['red', 'red'], ['blue', 'blue']]);
  assert.deepEqual(sizes('both', three), [9, 3, 3]);
  assert.deepEqual(sizes('none', three), [0, 0, 0]);
  assert.deepEqual(sizes('none', ['white', 'grey']), [1, 1, 1]);
  assert.deepEqual(sizes('one', ['white', 'grey']), [1, 1, 0]);
  assert.deepEqual(sizes('one', five), [9, 9, 2]);
  assert.deepEqual(sizes('one', ['green']), [0, 0, 0]);
  assert.equal(L.route('red', 0, 0), 'road + red');
  assert.equal(L.route('red', 1, 1), 'red + road');
  assert.equal(L.route('red', 0, 1), 'road + red + road');
});

test('the conditions agree with their definitions by lifting', () => {
  for (const road of ['none', 'one', 'both']) for (const on of [three, five, ['white'], []]) for (const [x, y] of L.families(road, on).all) {
    // both round trips can be prolonged to journeys from Ash to Birch, and journeys are equal if their ferries are
    if (road !== 'none') { const P = L.journeys(road, on, 0, 1); assert.ok(P.includes(x) && P.includes(y)); assert.equal(L.fits(road, x, y), x === y); }
    if (L.fits(road, x, y)) assert.ok(L.naive(road, x, y));
  }
});

test('centres', () => {
  const c = Object.fromEntries(Object.entries(L.MONOIDS).map(([n, M]) => [n, plain(L.centre(M))]));
  assert.deepEqual(c, { 'functions Bool → Bool': ['id'], 'three things in a row': ['id'], 'symmetries of a square': ['id', 'r²'], 'quarter turns only': ['id', 'r', 'r²', 'r³'] });
  for (const M of Object.values(L.MONOIDS)) {
    const E = Object.keys(M);
    for (const a of E) { assert.equal(L.times(M, 'id', a), a); for (const b of E) { assert.ok(L.times(M, a, b)); for (const d of E) assert.equal(L.times(M, L.times(M, a, b), d), L.times(M, a, L.times(M, b, d))); } }
    assert.equal(L.still(M).length, 0);   // the naive condition leaves nothing, not even the identity
  }
  const F = L.MONOIDS['functions Bool → Bool'];
  assert.equal(L.times(F, 'not', 'to true'), 'to false');
  assert.equal(L.times(F, 'to true', 'not'), 'to true');
});

test('hexagons', () => {
  const bad = Object.fromEntries(Object.keys(L.FAMILIES).map(k => [k, L.failures(k).length]));
  for (const k of ['zero', 'once', 'twice', 'thrice']) assert.equal(bad[k], 0);
  assert.ok(bad.mixed > 0 && bad.first > 0);
  assert.equal(L.functions(2, 3).length * L.functions(3, 2).length, 72);
  const r = L.hexagon('twice', [0, 1], [1, 0, 0]);   // the example in the text
  assert.deepEqual(plain([r.hf, r.fh, r.ka, r.kb, r.left, r.right]), [[1, 0], [1, 0, 0], [0, 1], [0, 1, 1], [0, 1], [0, 1]]);
  assert.equal(L.hexagon('mixed', [0, 1], [1, 0, 0]).ok, false);
});

test('fixed points of h ∘ f and f ∘ h are equally many', () => {
  const fix = k => k.filter((v, i) => v === i).length;
  for (const f of L.functions(2, 3)) for (const h of L.functions(3, 2)) assert.equal(fix(L.comp(h, f)), fix(L.comp(f, h)));
});

test('the small tables of the exercises', () => {
  // families in the product, and those on which the two functions into P(a, b) agree
  const end = (l, r) => Object.keys(l).flatMap(x => Object.keys(r).filter(y => l[x] === r[y]).map(y => x + y));
  assert.deepEqual(end({ 1: 'p', 2: 'p', 3: 'q' }, { u: 'p', v: 'r' }), ['1u', '2u']);
  // the equaliser: entries at the road for the four families of the ferries
  const { all } = L.families('one', three);
  assert.equal(all.filter(([x, y]) => L.route(x, 0, 1) === L.route(y, 0, 1)).length, 2);
  // wedge and naive conditions on addition modulo 3
  const Z = [0, 1, 2];
  assert.equal(Z.filter(x => Z.every(f => (f + x) % 3 === (x + f) % 3)).length, 3);
  assert.equal(Z.filter(x => Z.every(f => Z.every(g => (f + x + g) % 3 === x))).length, 0);
});
