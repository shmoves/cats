import test from 'node:test';
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import vm from 'node:vm';

const ctx = { window: {}, document: { querySelectorAll: () => [], addEventListener() {} }, console, structuredClone };
vm.createContext(ctx);
for (const f of ['widgets.js', 'widgets/III/6.1.js']) vm.runInContext(readFileSync(new URL(`../../src/${f}`, import.meta.url), 'utf8'), ctx);
const L = ctx.window.CatsLogic6_1, plain = x => JSON.parse(JSON.stringify(x));
const two = [0, 1], pairs = two.flatMap(c => two.map(d => [c, d]));

test('one list has many descriptions', () => {
  assert.ok(L.hits([0, 1, 2], [5, 7, 5]));
  assert.ok(L.hits([0, 1, 0], [5, 7]));
  assert.ok(!L.hits([0, 1, 2], [5, 7, 7]));
  assert.deepEqual([0, 1, 2, 3, 4].map(L.count), [0, 0, 2, 18, 96]);
});

test('ferries: numbers in the text, and the laws', () => {
  const size = on => pairs.map(([c, d]) => L.journeys(on, c, d).length);
  assert.deepEqual(size(['red', 'blue', 'green']), [2, 3, 2, 2]);   // Ash-X, Ash-Y, Birch-X, Birch-Y
  assert.deepEqual(size(['green']), [0, 1, 0, 0]);
  assert.deepEqual(size(['red']), [1, 1, 1, 1]);
  assert.deepEqual(size([]), [0, 0, 0, 0]);
  assert.equal(L.route('red', 0, 1), 'road + red + road');
  assert.equal(L.route('green', 0, 1), 'green');
  // wherever both roads exist, every journey is carried over
  for (const on of [['red'], ['blue', 'green'], ['red', 'blue', 'green']]) for (const p of pairs) for (const q of pairs) {
    const r = L.lift(on, p, q);
    if (r.west && r.east) assert.ok(r.from.every(k => r.to.includes(k)));
  }
  assert.equal(L.lift(['red'], [0, 0], [1, 0]).west, false);
});

test('closed relations', () => {
  const closed = Object.fromEntries(Object.entries(L.PRESETS).map(([n, t]) => [n, L.missing(L.make(t)).length === 0]));
  assert.deepEqual(closed, { 'c ≤ d': true, 'c < d': true, '2c ≤ d + 1': true, 'c = d': false, 'c + d is even': false, 'd ≤ c': false });
  assert.deepEqual([...L.closure(L.make(L.PRESETS['c = d']))].sort(), [...L.make(L.PRESETS['c ≤ d'])].sort());
  for (const t of Object.values(L.PRESETS)) {
    const R = L.closure(L.make(t));
    assert.equal(L.missing(R).length, 0);
    for (const m of L.missing(L.make(t))) { const [c, d] = L.demandedBy(L.make(t), m); assert.ok(m[0] <= c && d <= m[1]); }
    // rows and columns describe the same table
    for (let c = 0; c < L.N; c++) for (let d = 0; d < L.N; d++) {
      const l = L.left(R, c), r = L.right(R, d);
      assert.equal(L.has(R, c, d), l !== null && l <= d);
      assert.equal(L.has(R, c, d), r !== null && c <= r);
    }
  }
  const less = L.make(L.PRESETS['c < d']);
  assert.equal(L.left(less, 4), null);
  assert.equal(L.right(less, 0), null);
});

test('one square for the pair, exactly when both small squares hold', () => {
  const v = (f, t) => Object.values(plain(L.verdicts(f, t)));
  assert.deepEqual(v('fare', 'still'), [true, true, true]);
  assert.deepEqual(v('total', 'adds'), [true, true, true]);
  assert.deepEqual(v('half', 'still'), [true, false, false]);
  assert.deepEqual(v('half', 'adds'), [false, true, false]);
  assert.deepEqual(v('fare', 'adds'), [false, false, false]);
  assert.deepEqual(v('total', 'still'), [false, false, false]);
  for (const f of Object.keys(L.FAMILIES)) for (const t of Object.keys(L.TARGETS)) { const [l, r, p] = v(f, t); assert.equal(p, l && r); }
  assert.deepEqual(plain(L.square('half', 'adds', 'red', L.ADD.pair)), { n: 1, first: 7, after: 9, ok: false });
});
