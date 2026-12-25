import test from 'node:test';
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import vm from 'node:vm';

const ctx = { window: {}, document: { querySelectorAll: () => [], addEventListener() {} }, console, structuredClone };
vm.createContext(ctx);
for (const f of ['widgets.js', 'widgets/II/1.2.js']) vm.runInContext(readFileSync(new URL(`../../src/${f}`, import.meta.url), 'utf8'), ctx);
const L = ctx.window.CatsLogic1_2, plain = x => JSON.parse(JSON.stringify(x));
const size = (s, t) => L.families(s, t).length;

test('sizes of limits used in the text', () => {
  assert.equal(size('One point', ['City']), 3);
  assert.equal(size('Two points', ['City', 'Person']), 6);
  assert.equal(size('Two points', ['City', 'City']), 9);
  assert.equal(size('One arrow', ['City', 'Country']), 3);
  assert.equal(size('Two arrows into one', ['City', 'Person', 'Country']), 3);
  assert.equal(size('Two arrows into one', ['City', 'City', 'Country']), 5); // 2·2 + 1·1
  assert.equal(size('Two parallel arrows', ['City', 'Country']), 3);
  assert.deepEqual(plain(L.families('Two arrows into one', ['City', 'Person', 'Country'])), [[0, 0, 0], [1, 0, 0], [2, 1, 1]]);
});

test('a drawing does not determine the diagram, nor the limit', () => {
  const same = plain(L.sameDrawing('One arrow', ['City', 'Country']));
  assert.ok(same.some(o => o.shape === 'Two arrows into one' && o.limit === 5));
  assert.ok(same.some(o => o.shape === 'Two parallel arrows' && o.limit === 3));
  assert.ok(plain(L.sameDrawing('One point', ['City'])).some(o => o.shape === 'Two points' && o.limit === 9));
});

test('functor or not', () => {
  assert.equal(L.isFunctor('One arrow', ['Country', 'City']), false);
  assert.equal(L.isFunctor('One arrow', ['City', 'City']), true);
  assert.equal(L.isFunctor('Two arrows out of one', ['Country', 'City', 'City']), true);
});

test('cones from a two-element apex correspond to functions into the limit', () => {
  const n = Object.values(L.SETUPS).map(([s, t]) => plain(L.conesFrom(s, t, 2)));
  assert.deepEqual(n, [{ all: 36, cones: 36 }, { all: 36, cones: 9 }, { all: 144, cones: 9 }]);
  // The same for every diagram of the tool and apexes of 0 to 2 elements.
  for (const shape of Object.keys(L.SHAPES)) for (const t of ctx.window.CatsLogic.functions(L.SHAPES[shape].objects.length, 3)) {
    const sets = t.map(i => L.NAMES[i]);
    if (L.isFunctor(shape, sets)) for (const k of [0, 1, 2]) assert.equal(L.conesFrom(shape, sets, k).cones, size(shape, sets) ** k);
  }
});

test('a broken triangle', () => {
  const [u, v] = L.triangles('Two arrows into one', ['City', 'Person', 'Country'], [[0, 2], [1, 1], [0, 1]]);
  assert.deepEqual([plain(u.rows.map(r => r.ok)), plain(v.rows.map(r => r.ok))], [[true, true], [false, true]]);
});

test('kinds of triangles', () => {
  const count = s => ['c', 'l', 'm'].map(k => L.allTriangles(s).filter(t => t.kind === k).length);
  assert.deepEqual(count('Two points'), [0, 0, 2]);
  assert.deepEqual(count('Two arrows into one'), [2, 2, 3]);
});
