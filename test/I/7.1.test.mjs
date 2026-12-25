import test from 'node:test';
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import vm from 'node:vm';

const ctx = { window: {}, document: { querySelectorAll: () => [], addEventListener() {} }, console, structuredClone };
for (const f of ['../../src/widgets.js', '../../src/widgets/I/7.1.js']) vm.runInNewContext(readFileSync(new URL(f, import.meta.url), 'utf8'), ctx);
const L = ctx.window.CatsLogic7_1, sq = n => n * n;

test('types and values of nested containers', () => {
  assert.equal(L.typeOf(['opt', 'list']), 'Option (List Nat)');
  assert.equal(L.typeOf(['pair', 'opt', 'opt']), 'String × (Option (Option Nat))');
  const [x, , none] = L.samples(['opt', 'list']);
  assert.equal(L.show(x), 'some [2, 3, 5]');
  assert.equal(L.show(L.lift(sq, 2)(x)), 'some [4, 9, 25]');
  assert.equal(L.show(L.lift(sq, 2)(none)), 'none');
  assert.equal(L.show(L.samples(['opt', 'opt'])[0]), 'some (some 2)');
});

test('mapping keeps the number of numbers, and respects identity and composition, in every stack', () => {
  const ks = Object.keys(L.LAYERS), stacks = [...ks.map(a => [a]), ...ks.flatMap(a => ks.map(b => [a, b])), ...ks.flatMap(a => ks.flatMap(b => ks.map(c => [a, b, c])))];
  for (const s of stacks) for (const x of L.samples(s)) {
    const go = f => L.show(L.lift(f, s.length)(x));
    assert.equal(go(n => n), L.show(x));
    assert.equal(L.show(L.lift(n => n + 1, s.length)(L.lift(sq, s.length)(x))), go(n => n * n + 1));
    assert.equal(L.numbers(L.lift(sq, s.length)(x)), L.numbers(x));
  }
});

test('the product of two categories is a category; sizes multiply', () => {
  for (const C of Object.values(L.left)) for (const D of Object.values(L.right)) {
    const P = L.product(C, D), key = a => a && [a.f, a.g].join();
    assert.equal(P.objects.length, C.objects.length * D.objects.length);
    assert.equal(P.arrows.length, C.arrows.length * D.arrows.length);
    for (const h of P.arrows) {
      const id = ([a, b]) => P.arrows.find(x => x.f === 'id ' + a && x.g === 'id ' + b);
      assert.equal(key(P.comp(id(h.to), h)), key(h));
      assert.equal(key(P.comp(h, id(h.from))), key(h));
      for (const k of P.arrows) for (const l of P.arrows) if (P.comp(k, h) && P.comp(l, k)) assert.equal(key(P.comp(l, P.comp(k, h))), key(P.comp(P.comp(l, k), h)));
      const r = L.routes(C, D, h.f, h.g), arr = ([f, g]) => P.arrows.find(x => x.f === f && x.g === g);
      for (const [one, two] of [r.first, r.second]) assert.equal(key(P.comp(arr(two), arr(one))), key(h));
    }
  }
  assert.equal(L.product(L.left.arrow, L.right.arrow).arrows.length, 9); // used in the text
});

test('squares: the examples in the text, and the count', () => {
  const b = { top: 'p1', bottom: 'p1', west: 'x2', east: 'x2' };
  assert.equal(L.square(b).same, false);
  assert.deepEqual([...L.square(b).at(3)], [4, 8, 6, 7]);
  assert.equal(L.square({ ...b, bottom: 'p2' }).same, true);
  assert.equal(L.square({ ...b, west: 'p2', east: 'p2' }).same, true);
  // recount without the coefficients, by comparing values
  const F = { id: n => n, p1: n => n + 1, p2: n => n + 2, x2: n => 2 * n, zero: () => 0 }, ks = Object.keys(F);
  let good = 0;
  for (const t of ks) for (const o of ks) for (const w of ks) for (const e of ks) good += [0, 1, 2, 3].every(n => F[e](F[t](n)) === F[o](F[w](n)));
  assert.deepEqual({ ...L.countSquares() }, { all: 625, good });
});

test('exactly one m satisfies both triangles, whatever f and g are', () => {
  for (const f of [[0, 0], [0, 1], [1, 0], [1, 1]]) for (const g of [[0, 0], [0, 1], [1, 0], [1, 1]]) assert.deepEqual({ ...L.countM(f, g) }, { all: 256, left: 16, right: 16, both: 1 });
});
