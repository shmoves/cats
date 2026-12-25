import test from 'node:test';
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import vm from 'node:vm';

const ctx = { window: {}, document: { querySelectorAll: () => [], addEventListener() {} }, console, structuredClone };
for (const f of ['../../src/widgets.js', '../../src/widgets/II/3.1.js']) vm.runInNewContext(readFileSync(new URL(f, import.meta.url), 'utf8'), ctx);
const L = ctx.window.CatsLogicII3_1, { functions } = ctx.window.CatsLogic;
const plain = x => JSON.parse(JSON.stringify(x));

// The universal property, checked by brute force against every cone X -> A with at most 2 points.
function universal(f, g, p) {
  const fork = q => q.every(x => f[x] === g[x]);
  if (!fork(p)) return false;
  for (const n of [0, 1, 2]) for (const q of functions(n, f.length)) {
    if (!fork(q)) continue;
    if ([...functions(n, p.length)].filter(m => m.every((c, i) => p[c] === q[i])).length !== 1) return false;
  }
  return true;
}

test('the verdict on an equaliser candidate matches the universal property', () => {
  const f = [0, 1, 2, 0];
  for (const g of functions(4, 3)) for (const mult of functions(4, 3)) {
    const r = L.judge(f, g, mult), p = mult.flatMap((k, x) => Array(k).fill(x));
    assert.equal(!r.wrong.length && !r.missing.length && !r.doubled.length, universal(f, g, p), `${g} / ${mult}`);
    if (!r.wrong.length) assert.equal(r.arrows, [...functions(r.solutions.length, p.length)].filter(m => m.every((c, i) => p[c] === r.solutions[i])).length);
  }
});

test('the join has as many pairs as its rectangles', () => {
  for (const l of functions(3, 3)) for (const r of functions(4, 3)) {
    const j = L.join(l, r, [0, 1, 2]);
    assert.equal(j.pairs.length, j.blocks.reduce((n, b) => n + b.l * b.r, 0));
  }
});

test('classes are the coequaliser: labellings that respect the arrows are functions on classes', () => {
  for (const edges of [[], [[0, 1], [1, 2]], [[0, 1], [2, 1], [3, 3]], [[0, 1], [2, 3], [1, 3]], [[0, 0]]]) {
    const cs = L.classes(4, edges);
    const cocones = [...functions(4, 3)].filter(h => !L.clashes(edges, h).length);
    assert.equal(cocones.length, 3 ** cs.length);
    for (const h of cocones) for (const c of cs) assert.equal(new Set(c.map(x => h[x])).size, 1);
    assert.deepEqual(plain(cs.flat().sort()), [0, 1, 2, 3]);
  }
  assert.deepEqual(plain(L.indirect(4, [[0, 1], [2, 1]])), [0, 1, 2]);
  assert.equal(L.indirect(4, [[0, 1]]), null);
  // The example in the text.
  assert.deepEqual(plain(L.classes(6, [[0, 1], [1, 2], [4, 5]])), [[0, 1, 2], [3], [4, 5]]);
});

test('which functor preserves which limit', () => {
  const table = Object.fromEntries(Object.keys(L.FUNCTORS).map(f => [f, Object.keys(L.DIAGRAMS).map(d => { const r = L.compare(f, d); return r.preserved ? 'ok' : `${r.missed.length ? 'miss' : ''}${r.collided.length ? 'collide' : ''}`; })]));
  assert.deepEqual(table, {
    reader: ['ok', 'ok', 'ok', 'ok'],
    option: ['collide', 'miss', 'ok', 'ok'],
    tagged: ['collide', 'miss', 'ok', 'ok'],
    constant: ['collide', 'miss', 'ok', 'ok'],
    bags: ['ok', 'collide', 'miss', 'collide'],
  });
  const o = L.compare('option', 'product');
  assert.deepEqual([o.source.length, o.target.length], [5, 9]);
  for (const f of Object.keys(L.FUNCTORS)) for (const d of Object.keys(L.DIAGRAMS)) {
    const r = L.compare(f, d);
    assert.ok(r.source.length && r.target.length);
    for (const s of [...r.source.map(v => L.showSource(r, v)), ...r.target.map(t => L.showTarget(r, t))]) assert.doesNotMatch(s, /undefined|null|object/);
  }
});

test('numbers quoted in the text and the exercises', () => {
  const agree = (n, f, g) => [...Array(n).keys()].filter(x => f(x) === g(x));
  assert.deepEqual(agree(6, x => (x * x) % 6, x => x), [0, 1, 3, 4]);
  // The pullback of the same two functions has 6 pairs, not 4 elements.
  const pairs = [...Array(6).keys()].flatMap(a => [...Array(6).keys()].filter(b => (a * a) % 6 === b).map(b => [a, b]));
  assert.equal(pairs.length, 6);
  // Pushout {1,2,3} <- {x,y} -> {p,q}, x to 1 and p, y to 2 and p.
  assert.deepEqual(plain(L.classes(5, [[0, 3], [1, 3]])), [[0, 1, 3], [2], [4]]);
});
