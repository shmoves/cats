import test from 'node:test';
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import vm from 'node:vm';

const ctx = { window: {}, console };
vm.runInNewContext(readFileSync(new URL('../../src/widgets/III/5.1.js', import.meta.url), 'utf8'), ctx);
const L = ctx.window.CatsLogicIII5_1;
const plain = x => JSON.parse(JSON.stringify(x));

test('both round trips end where the monad itself ends', () => {
  for (const id of Object.keys(L.MONADS)) for (const route of ['em', 'kl']) for (const q of ['object', 'arrow', 'unit', 'mult']) {
    const n = Math.max(1, L.samples(id, q).length);
    for (let k = 0; k < n; k++) {
      const s = L.steps(id, route, q, k);
      assert.equal(s.at(-1)[1], L.direct(id, q, k), `${id} ${route} ${q} ${k}`);
      if (q !== 'object') assert.equal(s[0][1], L.samples(id, q)[k]);
      assert.doesNotMatch(JSON.stringify(s), /undefined|null|object Object/);
    }
  }
  assert.equal(L.steps('list', 'kl', 'arrow', 0)[1][1], '[[3], [4]]');
  assert.equal(L.direct('option', 'mult', 1), 'none');
  assert.equal(L.samples('option', 'mult')[0], 'some (some 2)');
  assert.equal(L.direct('writer', 'mult', 0), '(2, “ab”)');
});

test('the sample monads obey the laws on their samples', () => {
  for (const m of Object.values(L.MONADS)) for (const t of m.t) {
    assert.deepEqual(plain(m.mu(m.eta(t))), plain(t));
    assert.deepEqual(plain(m.mu(m.map(m.eta)(t))), plain(t));
  }
});

test('extending programs respects composition', () => {
  for (const fx of L.F_OUT) for (const fy of L.F_OUT) for (const ga of L.G_OUT) for (const gb of L.G_OUT) for (const w of L.WORDS) {
    const f = { x: fx, y: fy }, g = { a: ga, b: gb };
    assert.equal(L.extend(L.fish(g, f))(w), L.extend(g)(L.extend(f)(w)));
  }
});

test('targets: the solutions fit, and the impossible ones are out of reach', () => {
  for (const t of L.TARGETS) if (t.sol) assert.deepEqual(plain(L.sizes(t.sol)), plain(t.sizes));
  const all = []; for (let i = 0; i < 256; i++) all.push([0, 1, 2, 3].map(j => (i >> 2 * j) & 3));
  for (const t of L.TARGETS) {
    const hits = all.filter(c => L.same(L.sizes(c), t.sizes));
    assert.deepEqual(plain(hits), t.sol ? [plain(t.sol)] : [], t.id);
  }
  // with any number of inputs: 2^k is never 3
  for (let k = 0; k < 20; k++) assert.notEqual(2 ** k, 3);
  assert.equal(L.functorName([1, 0, 1, 0]), '1 + X²');
  assert.equal(L.functorName([0, 0, 0, 0]), '0');
  assert.equal(L.functorName([2, 1, 0, 3]), '2 + X + 3·X³');
});

test('ways down: five expressions with four factors, all connected by associativity', () => {
  const ways = n => { let front = [plain(L.VARS[n])]; while (front[0].length > 1) front = front.flatMap(xs => xs.slice(1).map((_, i) => L.step(xs, i, L.pairTree))); return front.map(x => x[0]); };
  assert.equal(ways(3).length, 2); assert.equal(ways(4).length, 6);
  const trees = [...new Map(ways(4).map(t => [L.write(t), t])).values()];
  assert.equal(trees.length, 5);
  for (const s of trees) for (const t of trees) {
    const p = L.derive(s, t);
    assert.ok(p.length <= 3);                              // a pentagon: at most two steps
    for (const o of L.OPS) if (o.assoc) assert.equal(L.evalTree(o, s), L.evalTree(o, t));
  }
  for (const o of L.OPS) if (!o.assoc) assert.ok(new Set(ways(3).map(t => L.evalTree(o, t))).size > 1, o.id);
  assert.equal(L.arrowName(4, 1), 'id × μ × id');
});
