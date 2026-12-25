import test from 'node:test';
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import vm from 'node:vm';

const ctx = { window: {}, document: { querySelectorAll: () => [], addEventListener() {} }, console, structuredClone };
for (const f of ['../src/widgets.js', '../src/widgets/10.2.js']) vm.runInNewContext(readFileSync(new URL(f, import.meta.url), 'utf8'), ctx);
const L = ctx.window.CatsLogic10_2;
const J = x => JSON.stringify(x);

test('which operations obey which law', () => {
  const laws = Object.fromEntries(L.OPS.map(op => [op.key, ['assoc', 'left', 'right'].map(l => (L.lawHolds(op, l) ? 'y' : 'n')).join('')]));
  assert.equal(J(laws), J({ join: 'yyy', plus: 'yyy', minus: 'nny', mean: 'nnn', left: 'yny' }));
});

test('tiny endofunctors: tensors are functors, associative, with the stated unit', () => {
  const F = Object.keys(L.FUNCTORS), le = (a, b) => L.leq(L.FUNCTORS[a], L.FUNCTORS[b]);
  for (const t of Object.keys(L.TENSORS)) {
    const x = (a, b) => L.tensor(t, a, b), u = L.TENSORS[t].unit;
    for (const a of F) {
      assert.equal(x(u, a), a); assert.equal(x(a, u), a);
      for (const b of F) for (const c of F) {
        assert.equal(x(x(a, b), c), x(a, x(b, c)));
        if (le(a, b)) { assert.ok(le(x(a, c), x(b, c))); assert.ok(le(x(c, a), x(c, b))); }
      }
    }
  }
  const monoids = t => F.filter(T => { const m = L.monoidAt(t, T); return m.mu && m.eta; }).join('');
  assert.deepEqual(['comp', 'min', 'max'].map(monoids), ['IH', 'H', 'LIH']);
  assert.equal(L.tensor('comp', 'L', 'H') + L.tensor('comp', 'H', 'L'), 'LH');
});

test('candidates for μ on lists: which laws survive an exhaustive search over small lists', () => {
  const verdicts = Object.fromEntries(L.MUS.map(m => { const f = L.search(m.mu); return [m.key, ['assoc', 'left', 'right'].map(l => (f[l] ? 'n' : 'y')).join('')]; }));
  assert.equal(J(verdicts), J({ flat: 'yyy', first: 'yyn', back: 'nyn', strict: 'yyy' }));
});

test('values used in the text', () => {
  const p = L.paths(L.MUS[0].mu, [[[1, 2], [3]], [[4]]]);
  assert.equal(J(p), J({ outer: [[1, 2], [3], [4]], inner: [[1, 2, 3], [4]], viaOuter: [1, 2, 3, 4], viaInner: [1, 2, 3, 4] }));
  const back = L.paths(L.MUS[2].mu, [[[1], [2]], [[3], [4]]]);
  assert.equal(J([back.outer, back.inner, back.viaOuter, back.viaInner]), J([[[3], [4], [1], [2]], [[2, 1], [4, 3]], [2, 1, 4, 3], [4, 3, 2, 1]]));
});

test('flattening four layers: six orders, five bracketings', () => {
  // A stage is the list of remaining factors, each a bracketing. One μ joins two neighbours.
  const step = s => s.slice(1).map((_, i) => [...s.slice(0, i), `(${s[i]}${s[i + 1]})`, ...s.slice(i + 2)]);
  let paths = [['T', 'T', 'T', 'T']];
  for (let i = 0; i < 3; i++) paths = paths.flatMap(step);
  assert.equal(paths.length, 6);
  assert.equal(new Set(paths.map(String)).size, 5);
});
