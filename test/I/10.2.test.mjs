import test from 'node:test';
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import vm from 'node:vm';

const ctx = { window: {}, document: { querySelectorAll: () => [], addEventListener() {} }, console, structuredClone };
for (const f of ['../../src/widgets.js', '../../src/widgets/I/10.2.js']) vm.runInNewContext(readFileSync(new URL(f, import.meta.url), 'utf8'), ctx);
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

test('exercise "the same failures among numbers": the operations have the stated patterns', () => {
  const N = [0, 1, 2, 3, 4], all = f => N.every(x => N.every(y => N.every(z => f(x, y, z))));
  const pattern = m => [all((x, y, z) => m(m(x, y), z) === m(x, m(y, z))), all(x => m(0, x) === x), all(x => m(x, 0) === x)].map(b => (b ? 'y' : 'n')).join('');
  assert.deepEqual([(x, y) => x + y, Math.max, (x, y) => y, (x, y) => Math.abs(x - y), (x, y) => 2 * x + y].map(m => pattern((x, y) => m(x, y))),
    ['yyy', 'yyy', 'yyn', 'nyy', 'nyn']);
});

test('flattening four layers: six orders, five bracketings', () => {
  // A stage is the list of remaining factors, each a bracketing. One μ joins two neighbours.
  const step = s => s.slice(1).map((_, i) => [...s.slice(0, i), `(${s[i]}${s[i + 1]})`, ...s.slice(i + 2)]);
  let paths = [['T', 'T', 'T', 'T']];
  for (let i = 0; i < 3; i++) paths = paths.flatMap(step);
  assert.equal(paths.length, 6);
  assert.equal(new Set(paths.map(String)).size, 5);
});
