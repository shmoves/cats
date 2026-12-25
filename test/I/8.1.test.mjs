import test from 'node:test';
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import vm from 'node:vm';

const ctx = { window: {}, document: { querySelectorAll: () => [], addEventListener() {} }, console };
vm.createContext(ctx);
for (const f of ['widgets.js', 'widgets/I/8.1.js']) vm.runInContext(readFileSync(new URL(`../../src/${f}`, import.meta.url), 'utf8'), ctx);
const { CatsLogic: G, CatsLogic8_1: L } = ctx.window;
const same = (a, b) => assert.equal(JSON.stringify(a), JSON.stringify(b));

// Count the arrows h : X -> Z with act(h(x), a) = act'(x, a) by trying them all.
const brute = (X, Z) => [...G.functions(X.length, Z.length)].filter(h => h.every((z, x) => X[x].every((v, a) => Z[z][a] === v))).length;

test('there are b^a functions, also in the empty cases', () => {
  for (let a = 0; a <= 3; a++) for (let b = 0; b <= 3; b++) assert.equal(L.all(a, b).length, b ** a);
});

test('the number of explanations agrees with brute force', () => {
  const rows = L.all(2, 2);
  for (const pick of G.functions(3, 4)) for (const n of [0, 1, 2]) for (const x of G.functions(n, 4)) {
    const Z = pick.map(i => rows[i]), X = x.map(i => rows[i]);
    assert.equal(L.explanations(X, Z), brute(X, Z));
  }
});

test('a candidate is a function object exactly when every function occurs once', () => {
  const rows = L.all(2, 2);
  for (let size = 0; size <= 5; size++) for (const pick of G.functions(size, 4)) {
    const Z = pick.map(i => rows[i]), { missing, repeated } = L.flaws(Z, 2, 2);
    const universal = [0, 1, 2].every(n => { const s = L.survey(Z, n, 2, 2); return s.one === s.total; });
    assert.equal(universal, !missing.length && !repeated.length);
    assert.equal(universal, size === 4 && new Set(pick).size === 4);
  }
});

test('currying is a bijection between the 64 tables and the 64 functions Z -> B^A', () => {
  const seen = new Set();
  for (const flat of G.functions(6, 2)) {
    const g = [flat.slice(0, 2), flat.slice(2, 4), flat.slice(4, 6)], h = L.curry(g, 2, 2);
    same(L.uncurry(h, 2, 2), g);
    same(L.columns(L.columns(g)), g);
    seen.add(h.join());
  }
  assert.equal(seen.size, 64);
});

test('orders: products exist, and the function object has the universal property', () => {
  for (const o of L.ORDERS) {
    const O = L.order(o);
    assert.notEqual(O.top, null);
    for (const a of O.ids) for (const b of O.ids) {
      assert.notEqual(O.meet(a, b), null);
      const e = O.exp(a, b);
      if (e === null) { assert.ok(O.rivals(a, b).length > 1); continue; }
      for (const z of O.ids) assert.equal(O.le(O.meet(z, a), b), O.le(z, e));
      assert.equal(O.le(a, b), e === O.top);
    }
  }
});

test('the special orders behave as the page says', () => {
  const missing = o => { const O = L.order(o); return O.ids.flatMap(a => O.ids.filter(b => O.exp(a, b) === null)).length; };
  same(L.ORDERS.map(o => missing(o) > 0), [false, false, false, true]);
  const line = L.order(L.ORDERS[0]);
  for (const a of line.ids) for (const b of line.ids) assert.equal(line.exp(a, b), a <= b ? 4 : b);
  const sets = L.order(L.ORDERS[1]), has = i => new Set(L.ORDERS[1].names[i].replace('∅', ''));
  for (const a of sets.ids) for (const b of sets.ids) for (const p of 'abc') assert.equal(has(sets.exp(a, b)).has(p), !has(a).has(p) || has(b).has(p));
});
