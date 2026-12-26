import test from 'node:test';
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import vm from 'node:vm';

const ctx = { window: {}, console };
vm.runInNewContext(readFileSync(new URL('../../src/widgets/III/5.2.js', import.meta.url), 'utf8'), ctx);
const L = ctx.window.CatsLogicIII5_2;
const plain = x => JSON.parse(JSON.stringify(x));
const functions = (n, m) => { let out = [[]]; for (let i = 0; i < n; i++) out = out.flatMap(f => Array.from({ length: m }, (_, k) => [...f, k])); return out; };

test('rewiring is contravariant, and the table of arrows is m to the n', () => {
  const v = ['a', 'b', 'c'];
  for (const f of functions(3, 3)) for (const g of functions(2, 3)) assert.deepEqual(plain(L.rewire(L.compose(f, g), v)), plain(L.rewire(g, L.rewire(f, v))));
  for (let m = 0; m < 4; m++) for (let n = 0; n < 4; n++) assert.equal(functions(n, m).length, m ** n);
  assert.equal(functions(1, 0).length, 0);
});

test('names of wirings', () => {
  assert.equal(L.describe([1, 0], 2).name, 'the swap');
  assert.equal(L.describe([2], 3).name, 'projection number 2');
  assert.equal(L.describe([0, 0], 1).name, 'a diagonal: it duplicates the only input');
  assert.equal(L.describe([], 2).name, 'the only arrow to 0');
  assert.equal(L.describe([0], 1).name, 'the identity of 1');
  assert.equal(L.describe([0, 2], 3).name, 'an arrow that keeps some places, in their order');
  assert.equal(functions(3, 3).filter(f => L.describe(f, 3).iso).length, 6);
  for (let m = 0; m < 4; m++) for (let n = 0; n < 4; n++) for (const f of functions(n, m)) {
    const d = L.describe(f, m);
    assert.equal(d.iso, n === m && new Set(f).size === n);
    if (/duplicates/.test(d.name)) assert.ok(d.dup.length);
  }
});

test('substitution: units, associativity, and the examples of the chapter', () => {
  const ws = plain(L.words(2, 3)); assert.equal(ws.length, 15);
  for (const w of ws) assert.deepEqual(plain(L.plug(w, [[0], [1]])), w);
  for (const t of plain(L.words(2, 2))) for (const a of ws) for (const b of ws) {
    const f = [[1, 0], [0, 0, 1]];
    assert.deepEqual(plain(L.plug(L.plug(t, [a, b]), f)), plain(L.plug(t, [L.plug(a, f), L.plug(b, f)])));
  }
  assert.equal(L.show(L.plug([0, 1, 0], [[0, 1], [2]]), 'xyz'), 'xyzxy');
  assert.equal(L.show(L.plug([0, 1, 0], [[1, 2], [0]]), 'xyz'), 'yzxyz');
  assert.equal(L.show([], 'xy'), 'e');
});

test('every model is a monoid and respects composition', () => {
  for (const [id, m] of Object.entries(L.MODELS)) {
    const xs = [...m.v, m.one, ...m.probe.flat()];
    for (const a of xs) { assert.equal(m.mul(a, m.one), a); assert.equal(m.mul(m.one, a), a); for (const b of xs) for (const c of xs) assert.equal(m.mul(m.mul(a, b), c), m.mul(a, m.mul(b, c)), id); }
    for (const t of L.words(2, 3)) for (const u of L.words(3, 2)) for (const v of L.words(3, 2))
      assert.equal(L.value(m, L.plug(t, [u, v]), m.v), L.value(m, t, [L.value(m, u, m.v), L.value(m, v, m.v)]));
  }
  assert.equal(L.value(L.MODELS.times, [1, 0, 0], [3, 2]), 18);
  assert.equal(L.value(L.MODELS.strings, [1, 0, 0], ['ab', 'c']), 'cabab');
});

test('collapsing: the probes are enough, and the table of the exercise is right', () => {
  const ws = L.words(2, 5), n = id => L.classes(id, ws).length;
  // more inputs do not separate more words
  const more = { plus: [-2, 0, 1, 3, 7], times: [-2, 0, 1, 3, 5], strings: ['', 'a', 'ab', 'b'], max: [0, 1], xor: [0, 1], first: ['e', 'a', 'b'], point: ['*'] };
  for (const id of Object.keys(L.MODELS)) for (const c of L.classes(id, ws)) for (const a of more[id]) for (const b of more[id])
    assert.equal(new Set(plain(c).map(w => L.value(L.MODELS[id], w, [a, b]))).size, 1, id);
  assert.deepEqual(plain(L.classes('plus', ws)), plain(L.classes('times', ws)));
  assert.equal(n('strings'), ws.length);
  assert.deepEqual([n('max'), n('xor'), n('first'), n('point')], [4, 4, 5, 1]);
  const holds = id => plain(L.laws(id)).map(l => l.holds);
  assert.deepEqual(holds('max'), [true, true, false, true]);
  assert.deepEqual(holds('xor'), [true, false, true, true]);
  assert.deepEqual(holds('first'), [false, true, false, true]);
  assert.deepEqual(holds('strings'), [false, false, false, false]);
  assert.deepEqual(holds('plus'), [true, false, false, false]);
});

test('matrices: substitution of commutative words is the matrix product', () => {
  const count = (w, m) => Array.from({ length: m }, (_, i) => w.filter(x => x === i).length);
  const mul = (g, f) => g.map(r => f[0].map((_, k) => r.reduce((s, x, j) => s + x * f[j][k], 0)));
  const ws = plain(L.words(2, 3));
  for (const a of ws) for (const b of ws) { const g = [[0, 1, 1], [0]], f = [a, b]; assert.deepEqual(g.map(w => count(plain(L.plug(w, f)), 2)), mul(g.map(w => count(w, 2)), f.map(w => count(w, 2)))); }
  assert.deepEqual(mul([[1, 2], [1, 0]], [[1, 1], [0, 3]]), [[1, 7], [1, 1]]);
});
