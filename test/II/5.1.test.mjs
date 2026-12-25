import test from 'node:test';
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import vm from 'node:vm';

const ctx = { window: {}, document: { querySelectorAll: () => [], addEventListener() {} }, console, structuredClone };
vm.createContext(ctx);
for (const f of ['widgets.js', 'widgets/II/5.1.js']) vm.runInContext(readFileSync(new URL(`../../src/${f}`, import.meta.url), 'utf8'), ctx);
const L = ctx.window.CatsLogic5_1, plain = x => JSON.parse(JSON.stringify(x)), cat = n => L.CATS.find(c => c.name === n);
const everywhere = f => { for (const c of L.CATS) for (const dir of ['in', 'out']) for (const a of c.objects) for (const b of c.objects) f(c, dir, a, b); };

test('the categories obey the laws', () => { for (const c of L.CATS) assert.deepEqual(plain(c.C.lawErrors()), [], c.name); });

test('fully faithful: natural families are exactly those of arrows, without repeats', () => everywhere((c, dir, a, b) => {
  const key = phi => JSON.stringify(L.slots(c, dir, a, b).map(s => phi[s.h]));
  const natural = [...L.families(c, dir, a, b)].filter(p => !L.failures(c, dir, a, p).length).map(key).sort();
  const arrows = [...L.candidates(c, dir, a, b)].map(f => key(L.fromArrow(c, dir, a, f))).sort();
  assert.deepEqual(natural, arrows, `${c.name} ${dir} ${a} ${b}`);
  assert.equal(new Set(arrows).size, arrows.length);
}));

test('the image of the identity is the arrow, and isomorphisms match', () => everywhere((c, dir, a, b) => {
  for (const f of L.candidates(c, dir, a, b)) {
    const phi = L.fromArrow(c, dir, a, f);
    assert.equal(phi['id' + a], f);
    assert.equal(L.bijective(c, dir, a, b, phi), c.C.inverse(f) !== null);
  }
}));

test('numbers quoted in the chapter', () => {
  const g = cat('Vertex and edge'), t = cat('The twins');
  assert.deepEqual(plain(L.census(g, 'in', 'E', 'E')), { all: 4, natural: 1, bij: 2, iso: 1, arrows: 1 });
  assert.deepEqual(plain(L.census(g, 'in', 'V', 'E')), { all: 2, natural: 2, bij: 0, iso: 0, arrows: 2 });
  assert.equal(L.census(g, 'in', 'E', 'V').all, 0);
  assert.deepEqual(plain(L.census(t, 'in', 'A', 'B')), { all: 16, natural: 2, bij: 4, iso: 0, arrows: 2 });
  assert.equal(L.census(cat('Functions Bool → Bool'), 'in', 'X', 'X').all, 256);
});

test('orders: a transformation exists exactly when the elements are related', () => {
  for (const o of L.ORDERS) o.items.forEach((_, a) => o.items.forEach((_, b) => {
    assert.equal(L.compare(o, 'in', a, b).exists, o.le[a][b]);
    assert.equal(L.compare(o, 'out', a, b).exists, o.le[b][a]);
  }));
  const d = L.ORDERS[0], n = d.items.map(Number);
  n.forEach((x, i) => n.forEach((y, j) => assert.equal(d.le[i][j], y % x === 0)));
  assert.deepEqual(plain(L.compare(d, 'in', 3, 4).represents.map(c => d.items[c])), ['2']);
  assert.deepEqual(plain(L.compare(d, 'out', 1, 2).represents.map(c => d.items[c])), ['6']);
  const p = L.ORDERS[3];
  assert.deepEqual(plain(L.compare(p, 'in', 0, 2).represents), []);
  assert.deepEqual(plain(L.compare(p, 'in', 0, 1).represents), [0, 1]);
});
