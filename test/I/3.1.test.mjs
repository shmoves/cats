import test from 'node:test';
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import vm from 'node:vm';

const ctx = { window: {}, console };
vm.runInNewContext(readFileSync(new URL('../../src/widgets/I/3.1.js', import.meta.url), 'utf8'), ctx);
const L = ctx.window.CatsLogic3_1;
const all = (n, f) => L.range(n).flatMap(a => L.range(n).filter(b => f(a, b)).map(b => [a, b]));

test('free categories have as many arrows as paths', () => {
  const size = (n, edges) => L.paths(n, edges, 9).length;
  assert.equal(size(4, []), 4);
  assert.equal(size(4, [[0, 1], [1, 2], [2, 3]]), 10);            // chain of 4
  assert.equal(size(3, [[0, 1], [1, 2], [0, 2]]), 7);             // triangle: the long edge is not the composite
  assert.equal(size(4, [[0, 1], [0, 2], [1, 3], [2, 3], [0, 3]]), 11); // exercise "redundant"
  assert.equal(size(2, [[0, 1], [0, 1]]), 4);
  assert.equal(L.paths(1, [[0, 0], [0, 0]], 3).length, 1 + 2 + 4 + 8); // strings over two letters
});

test('cycles make hom-sets infinite, exactly where a cycle can be visited', () => {
  assert.equal(L.cycleEdge(3, [[0, 1], [1, 2], [0, 2]]), -1);
  assert.equal(L.cycleEdge(3, [[0, 1], [1, 1], [1, 2]]), 1);
  const e = L.endless(3, [[0, 1], [1, 1], [1, 2]]);
  assert.equal(JSON.stringify(e), JSON.stringify([[false, true, true], [false, true, true], [false, false, false]]));
});

test('kinds of orders', () => {
  const kind = (n, pairs) => { const o = L.order(n, pairs); return [o.preorder, o.partial, o.total].join(); };
  const num = [1, 2, 3, 6], len = [1, 1, 2, 3];
  assert.equal(kind(4, all(4, (a, b) => num[b] % num[a] === 0)), 'true,true,false');
  assert.equal(kind(4, all(4, (a, b) => a <= b)), 'true,true,true');
  assert.equal(kind(4, all(4, (a, b) => a < b)), 'false,false,false');
  assert.equal(kind(4, all(4, (a, b) => len[a] <= len[b])), 'true,false,false');
  assert.equal(kind(4, [[0, 1], [1, 0], [1, 2], [2, 1]]), 'false,false,false');
});

test('closure gives a preorder and merging a partial order, for every relation on 3 elements', () => {
  const cells = all(3, () => true);
  for (let code = 0; code < 512; code++) {
    const pairs = cells.filter((_, i) => code >> i & 1), c = L.closure(3, pairs);
    assert.ok(L.order(3, c).preorder);
    assert.equal(c.length === pairs.length, L.order(3, pairs).preorder);
    const m = L.merge(3, c);
    assert.ok(L.order(m.classes.length, m.pairs).partial);
  }
});

test('monoids', () => {
  const make = f => L.range(3).map(g => L.range(3).map(x => f(g, x)));
  const add = L.monoid(make((a, b) => (a + b) % 3)), max = L.monoid(make(Math.max)), first = L.monoid(make((a, b) => a || b));
  assert.deepEqual([add.isMonoid, add.unit, add.inverse.join()], [true, 0, '0,2,1']);
  assert.deepEqual([max.isMonoid, max.unit, max.inverse.filter(x => x === null).length], [true, 0, 2]);
  assert.deepEqual([first.isMonoid, first.asymmetric.length], [true, 1]);
  const sub = L.monoid(make((a, b) => (a - b + 3) % 3)), rps = L.monoid([[0, 1, 0], [1, 1, 2], [0, 2, 2]]);
  assert.deepEqual([sub.isMonoid, sub.unit, sub.right.join(), sub.left.length], [false, null, '0', 0]);
  assert.ok(sub.clashes.length && rps.clashes.length && rps.unit === null);
  assert.deepEqual([1, 2, 3].map(L.countMonoids), [1, 4, 33]);
});
