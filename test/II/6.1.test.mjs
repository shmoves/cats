import test from 'node:test';
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import vm from 'node:vm';

const ctx = { window: {}, document: { querySelectorAll: () => [], addEventListener() {} }, console, structuredClone };
vm.createContext(ctx);
for (const f of ['widgets.js', 'widgets/II/6.1.js']) vm.runInContext(readFileSync(new URL(`../../src/${f}`, import.meta.url), 'utf8'), ctx);
const L = ctx.window.CatsLogic6_1, fns = (n, m) => plain([...ctx.window.CatsLogic.functions(n, m)]), plain = x => JSON.parse(JSON.stringify(x));
const all = P => P.names.map((_, i) => i);

test('product: translations by unit and counit agree with the direct formula, and undo each other', () => {
  const A = L.ADJ.product, seen = new Set();
  for (const p of fns(3, 2)) for (const q of fns(3, 3)) {
    const m = A.toRight({ p, q });
    assert.deepEqual(plain(m), p.map((v, i) => [v, q[i]]));
    assert.deepEqual(plain(A.toLeft(m)), { p, q });
    seen.add(JSON.stringify(m));
  }
  assert.deepEqual(plain(A.count({ c: 3, a: 2, b: 3 })), [seen.size, seen.size]);
});

test('sum: the same', () => {
  const A = L.ADJ.sum, seen = new Set();
  for (const p of fns(2, 3)) for (const q of fns(3, 3)) {
    const g = A.toRight([p, q]);
    assert.deepEqual(plain(g), { p, q });
    assert.deepEqual(plain(A.toLeft(g)), [p, q]);
    seen.add(JSON.stringify(g));
  }
  assert.deepEqual(plain(A.count({ a: 2, b: 3, c: 3 })), [seen.size, seen.size]);
});

test('currying: the same', () => {
  const A = L.ADJ.curry, seen = new Set();
  for (const r of fns(2, 3)) for (const s of fns(2, 3)) {
    const g = A.toRight([r, s]);
    assert.deepEqual(plain(g), [r, s]);
    assert.deepEqual(plain(A.toLeft(g)), [r, s]);
    seen.add(JSON.stringify(g));
  }
  assert.deepEqual(plain(A.count({ z: 2, a: 2, b: 3 })), [seen.size, seen.size]);
});

test('orders: an adjoint exists exactly when all joins are respected, and answers all questions', () => {
  for (const [P, Q] of Object.values(L.PRESETS)) for (const [p, q, find] of [[P, Q, L.rightAdjoint], [L.flip(P), L.flip(Q), L.rightAdjoint]])
    for (const f of fns(P.names.length, Q.names.length)) {
      if (L.brokenMono(P, Q, f)) continue;
      const g = find(p, q, f).map(r => r.best), exists = !g.includes(null);
      assert.equal(exists, L.brokenJoin(p, q, f) === null);
      if (exists) for (const a of all(p)) for (const b of all(q)) assert.equal(q.le(f[a], b), p.le(a, g[b]));
    }
});

test('orders: the values used in the text', () => {
  const [P, Q, f] = L.PRESETS['A line'];
  assert.deepEqual(plain(L.rightAdjoint(P, Q, f).map(r => r.best)), [0, 2, 2, 4, 4]);
  assert.deepEqual(plain(L.leftAdjoint(P, Q, f).map(r => r.best)), [0, 1, 3, 3, null]);
  const [S, N, size] = L.PRESETS['Size of a subset'];
  assert.deepEqual(plain(L.rightAdjoint(S, N, size).map(r => r.best)), [0, null, 3]);
  assert.deepEqual(plain(L.leftAdjoint(S, N, size).map(r => r.best)), [0, null, 3]);
});

test('image, preimage and all-image are adjoint for every function', () => {
  for (const f of fns(3, 3)) { const { pairs, good } = L.agree(f, 3); assert.equal(pairs, 64); assert.equal(good, 64); }
  const f = [0, 0, 1, 2, 2], S = [true, true, true, true, false];
  assert.deepEqual(plain(L.some(f, S, 4)), [true, true, true, false]);
  assert.deepEqual(plain(L.every(f, S, 4)), [true, true, false, true]);
});

test('sizes', () => {
  const r = (n, a) => plain(L.respects(n, a));
  for (const a of [0, 1, 2, 3]) {
    assert.deepEqual(r('– × A', a), { sums: true, products: a === 1 });
    assert.deepEqual(r('(–)^A', a), { sums: a === 1, products: true });
    assert.deepEqual(r('– + A', a), { sums: a === 0, products: a === 0 });
  }
  assert.deepEqual(r('List', 0), { sums: false, products: false });
});
