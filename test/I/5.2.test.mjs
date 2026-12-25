import test from 'node:test';
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import vm from 'node:vm';

const ctx = { window: { CatsUI: { register() {} } }, document: {}, console };
vm.runInNewContext(readFileSync(new URL('../../src/widgets/I/5.2.js', import.meta.url), 'utf8'), ctx);
const L = ctx.window.CatsLogic5_2;
const env = { A: 2, B: 1, C: 3 };
const all = (src, e = env) => [...L.elements(L.parse(src), e)];

test('the number of listed elements is the size, and no element is listed twice', () => {
  for (const src of ['A', '0', 'Void', '1', 'Bool', '4', 'A × (B + C)', 'A + Void × C', 'Option (Option A)', 'A^3 + 2 × B', '(A + B) × (A + C)', 'A^0'])
    for (const e of [env, { A: 0, B: 2, C: 1 }, { A: 0, B: 0, C: 0 }]) {
      const xs = all(src, e);
      assert.equal(BigInt(xs.length), L.size(L.parse(src), e), src);
      assert.equal(new Set(xs).size, xs.length, src);
    }
});

test('parsing: precedence, brackets on output, errors', () => {
  assert.equal(L.show(L.parse('A + B * C')), 'A + B × C');
  assert.equal(L.show(L.parse('(A+B)×C')), '(A + B) × C');
  assert.equal(L.show(L.parse('(A×B)×C')), '(A × B) × C');
  assert.equal(L.show(L.parse('maybe (A+1)')), 'Option (A + 1)');
  assert.equal(L.show(L.parse('2 × Option A'), env), '2 × (1 + 2)');
  assert.equal(all('A + B × C')[2], 'inr (b₁, c₁)');
  for (const bad of ['', 'A +', 'A B', '(A', 'A )', 'Nat', 'List A', 'foo', 'A^9', '12', 'A^4 × A^4', '+', '^']) assert.throws(() => L.parse(bad), /./, bad);
});

test('the laws have equal polynomials, the non-laws do not', () => {
  const v = (l, r, e = env) => L.compare(L.parse(l), L.parse(r), e).verdict;
  for (const [l, r] of [['A × B', 'B × A'], ['A × (B × C)', '(A × B) × C'], ['A × Unit', 'A'], ['A + B', 'B + A'], ['A + (B + C)', '(A + B) + C'], ['A + Void', 'A'],
    ['A × Void', 'Void'], ['A × (B + C)', 'A × B + A × C'], ['1 + 1', 'Bool'], ['A + A', 'Bool × A'], ['Option (Option A)', '2 + A'], ['(A + B)^2', 'A^2 + 2 × (A × B) + B^2']]) assert.equal(v(l, r), 'iso', l);
  assert.equal(v('A', 'A'), 'equal');
  assert.equal(v('A + A', 'A × A'), 'coincidence');
  assert.equal(v('A + B × C', '(A + B) × (A + C)'), 'different');
  assert.equal(L.showPoly(L.poly(L.parse('(A + B)^2 + 3'))), 'A² + 2AB + B² + 3');
  assert.equal(L.showPoly(L.poly(L.parse('A × 0'))), '0');
});

test('different polynomials are always separated by some sizes', () => {
  const es = ['0', '1', 'A', 'A + A', 'A × A', 'A^6', 'B', 'A + B × C', '(A + B) × (A + C)', '1 + A'].map(L.parse);
  for (const e of es) for (const f of es) if (e !== f) {
    const at = L.separate(e, f);
    assert.notEqual(L.size(e, at), L.size(f, at));
  }
});

test('both addresses in the grid are elements of the two sides, each exactly once', () => {
  for (const law of Object.keys(L.LAWS)) for (const s of [{ A: 2, B: 2, C: 1 }, { A: 3, B: 0, C: 2 }, { A: 0, B: 1, C: 1 }]) {
    const { rows, cols } = L.grid(law, s), [lhs, rhs] = law.split(' ≅ ');
    const cells = f => rows.flatMap(a => cols.map(c => f(c)(a))).sort().join();
    assert.equal(cells(c => c.left), all(lhs, s).sort().join(), law);
    assert.equal(cells(c => c.right), all(rhs, s).sort().join(), law);
  }
});

test('lists by length', () => {
  for (const k of [0, 1, 2, 3]) for (let n = 0; n < 5; n++) {
    assert.equal(BigInt([...L.listsOf(k, n)].length), L.lists(k, n));
    assert.equal(L.shorter(k, n + 1), 1n + BigInt(k) * L.shorter(k, n)); // one more substitution
  }
  assert.equal(L.shorter(2, 4), 15n);
  assert.equal(L.formula(2), '−1');
  assert.equal(L.formula(3), '−1/2');
});
