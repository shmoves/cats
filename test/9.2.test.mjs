import test from 'node:test';
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import vm from 'node:vm';

const ctx = { window: {}, document: { querySelectorAll: () => [], addEventListener() {} }, console, structuredClone };
for (const f of ['../src/widgets.js', '../src/widgets/9.2.js']) vm.runInNewContext(readFileSync(new URL(f, import.meta.url), 'utf8'), ctx);
const L = ctx.window.CatsLogic9_2;
const inner = ['first', 'last', 'reverse', 'tail'], fair = Object.keys(L.NT).filter(n => L.NT[n].fair && L.NT[n].from === 'List');

test('both routes agree for every natural β, and biggest is caught by some input', () => {
  for (const a of inner) for (const b of fair) for (const v of L.INPUTS) assert.ok(L.square(a, b, v).same, `${b} ⋆ ${a}`);
  assert.ok(L.INPUTS.some(v => !L.square('first', 'biggest', v).same));
  const r = L.square('first', 'biggest', [[5], [1, 2, 3], [4, 6]]);
  assert.equal(L.show(r.one), 'some (some 5)');
  assert.equal(L.show(r.two), 'some (some 1)');
});

test('values quoted in the text', () => {
  const r = L.square('first', 'last', [[1, 2], [3, 4]]);
  assert.deepEqual([r.inside, r.outside, r.one].map(v => L.show(v)), ['[some 1, some 3]', 'some [3, 4]', 'some (some 3)']);
  assert.deepEqual([r.runsInsideFirst, r.runsOutsideFirst], [2, 1]);
});

test('all six orders end in the same value, in every chain, and the types fit', () => {
  assert.equal(new Set(L.PATHS).size, 6);
  for (const c of L.CHAINS) {
    assert.equal(new Set(L.PATHS.map(p => L.show(L.walk(c, p).at(-1).v))).size, 1);
    for (const [x, y] of [c.inner, c.outer]) assert.equal(L.NT[x].to, L.NT[y].from);
  }
  assert.equal(L.show(L.walk(L.CHAINS[0], 'IOIO').at(-1).v), '[[3]]');
  // Right side of the law = passing through the centre (1, 1).
  for (const p of L.PATHS) assert.equal(L.side(p) === 'right', L.walk(L.CHAINS[0], p).some(s => s.i === 1 && s.o === 1));
});

test('journeys: equally many on both sides, matching the matrix products, but no common member', () => {
  const vals = [0, 1, 2];
  for (const a of vals) for (const b of vals) for (const c of vals) for (const d of vals) {
    const t = { R: [a, b], S: [[c, d], [1, 2]], T: [2, 1] }, { left, right } = L.journeys(t), n = L.count(t);
    assert.deepEqual([left.length, right.length], [n.left, n.right]);
    assert.equal(n.left, n.right);
    assert.deepEqual([...left.map(L.showRight)].sort(), [...right.map(L.showRight)].sort());
    assert.equal(left.map(L.showLeft).filter(x => right.map(L.showRight).includes(x)).length, 0);
  }
  assert.equal(L.count({ R: [1, 1], S: [[2, 0], [1, 1]], T: [1, 1] }).left, 4);
});

test('the pentagon has a route of two steps and one of three', () => {
  const routes = [];
  const go = (n, seen) => { if (n === 2) return routes.push(seen.length); for (const m of L.near(n)) if (!seen.includes(m) && m !== 0) go(m, [...seen, m]); };
  go(0, []);
  assert.deepEqual(routes.sort(), [2, 3]);
  assert.notEqual(L.coin(2), L.coin(3));
});
