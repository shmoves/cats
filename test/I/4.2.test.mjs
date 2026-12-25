import test from 'node:test';
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import vm from 'node:vm';

const ctx = { window: {}, document: { querySelectorAll: () => [], addEventListener() {} }, console };
for (const f of ['widgets.js', 'widgets/I/4.2.js']) vm.runInNewContext(readFileSync(new URL(`../../src/${f}`, import.meta.url), 'utf8'), ctx);
const { CatsLogic: G, CatsLogic4_2: L } = ctx.window;
const same = (a, b) => assert.equal(JSON.stringify(a), JSON.stringify(b));

// Count the mediating arrows by trying every function X -> C.
const brute = (X, C) => [...G.functions(X.length, C.length)].filter(m => m.every((c, i) => C[c][1] === X[i][0] && C[c][2] === X[i][1])).length;
const pretenders = n => [...G.functions(n, 6)].map(f => f.map(i => L.CELLS[i]));

test('the number of mediating arrows agrees with brute force, for every target and small pretender', () => {
  for (const { points } of Object.values(L.TARGETS)) for (const n of [0, 1, 2]) for (const X of pretenders(n)) assert.equal(L.mediators(X, points), brute(X, points));
});

test('exactly the pairs and the six numbers are products', () => {
  const ok = Object.entries(L.TARGETS).filter(([, t]) => L.CELLS.every(c => L.over(t.points, ...c).length === 1)).map(([k]) => k);
  same(ok, ['All pairs', 'Six numbers']);
});

test('the survey of pretenders agrees with brute force', () => {
  for (const counts of [[1, 1, 1, 1, 1, 1], [1, 0, 1, 0, 1, 0], [2, 0, 1, 1, 2, 0], [0, 0, 0, 0, 0, 0], [3, 2, 2, 2, 2, 2]]) {
    const C = counts.flatMap((n, i) => Array(n).fill(['c', ...L.CELLS[i]]));
    for (const n of [0, 1, 2]) {
      const ms = pretenders(n).map(X => L.mediators(X, C));
      same(L.survey(counts, n), { total: ms.length, none: ms.filter(m => m === 0).length, one: ms.filter(m => m === 1).length, many: ms.filter(m => m > 1).length });
    }
  }
});

test('products in orders', () => {
  const byName = part => L.ORDERS.find(o => o.name.includes(part));
  const all = (part, expected) => {
    const o = byName(part), O = L.order(o);
    o.names.forEach((a, i) => o.names.forEach((b, j) => same(O.products(i, j).map(c => o.names[c]), [expected(a, b)].flat())));
  };
  const gcd = (a, b) => (b ? gcd(b, a % b) : a);
  all('1 to 5', (a, b) => String(Math.min(a, b)));
  all('12', (a, b) => String(gcd(+a, +b)));
  all('Subsets', (a, b) => (a === '∅' || b === '∅' ? '∅' : [...a].filter(x => b.includes(x)).join('') || '∅'));
  same(L.order(byName('rivals')).candidates(2, 3), [0, 1]);
  same(L.order(byName('rivals')).products(2, 3), []);
  same(L.order(byName('strangers')).candidates(0, 1), []);
});

test('an object of an order has at most one product with any other', () => {
  for (const o of L.ORDERS) { const O = L.order(o); o.names.forEach((_, i) => o.names.forEach((_, j) => assert.ok(O.products(i, j).length <= 1))); }
});

test('the opposite category satisfies the laws, transposes the table and undoes itself', () => {
  for (const c of [...G.CATEGORIES, L.PATH]) {
    const op = L.opposite(c), C = G.category(c), D = G.category(op);
    assert.equal(D.lawErrors().join(), '');
    same(L.opposite(op), c.name ? { objects: c.objects, arrows: c.arrows, table: c.table } : c);
    for (const [f] of c.arrows) assert.equal(C.epiFailures(f).length, D.monoFailures(f + 'ᵒᵖ').length);
  }
  const objs = ['A', 'B', 'C'];
  same(L.special(G.category(L.PATH))(objs), { initial: ['A'], terminal: ['C'] });
  same(L.special(G.category(L.opposite(L.PATH)))(objs), { initial: ['C'], terminal: ['A'] });
});
