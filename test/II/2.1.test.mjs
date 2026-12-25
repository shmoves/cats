import test from 'node:test';
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import vm from 'node:vm';

const ctx = { window: {}, document: { querySelectorAll: () => [], addEventListener() {} }, console, structuredClone };
vm.createContext(ctx);
for (const f of ['widgets.js', 'widgets/II/2.1.js']) vm.runInContext(readFileSync(new URL(`../../src/${f}`, import.meta.url), 'utf8'), ctx);
const L = ctx.window.CatsLogic2_1, fns = ctx.window.CatsLogic.functions, plain = x => JSON.parse(JSON.stringify(x));
const families = n => [...fns(n, 3)].flatMap(who => [...fns(n, 3)].flatMap(shop => [...fns(n, 2)].map(city => ({ who, shop, city }))));

test('the matching pairs, and the number of cones', () => {
  assert.deepEqual(plain(L.MATCHES), [[0, 0], [1, 0], [2, 1], [2, 2]]);
  for (const n of [0, 1, 2]) {
    const all = families(n), c = L.census(L.MATCHES, n);
    assert.equal(all.length, c.families);
    assert.equal(all.filter(L.isCone).length, c.cones);
  }
});

test('census and arrowsFor agree with trying every arrow', () => {
  const key = m => JSON.stringify(m), cones = families(2).filter(L.isCone);
  for (const [name, A] of Object.entries(L.APEXES)) {
    const count = {};
    let arrows = 0;
    for (const u of fns(2, A.length)) { const m = L.toCone(A, u); assert.ok(L.isCone(m)); count[key(m)] = (count[key(m)] ?? 0) + 1; arrows++; }
    for (const m of cones) assert.equal(L.arrowsFor(A, m), count[key({ who: m.who, shop: m.shop, city: m.city })] ?? 0, name);
    const c = L.census(A, 2);
    assert.deepEqual([arrows, Object.keys(count).length], [c.arrows, c.reached]);
    assert.equal(cones.every(m => L.arrowsFor(A, m) === 1), name === 'All matching pairs');
  }
  for (const m of families(2).filter(q => !L.isCone(q))) assert.equal(L.arrowsFor(L.MATCHES, m), 0);
});

test('composing with f: cones stay cones, the laws hold, and how many are reached', () => {
  const cones = families(2).filter(L.isCone), key = JSON.stringify;
  for (const f of fns(3, 2)) {
    const images = new Set(cones.map(m => { const n = L.precomp(m, f); assert.ok(L.isCone(n)); return key(n); }));
    assert.equal(images.size, 4 ** new Set(f).size);
    for (const g of [[0], [2, 1], [1, 1, 0]]) for (const m of cones.slice(0, 5)) assert.equal(key(L.precomp(L.precomp(m, f), g)), key(L.precomp(m, g.map(x => f[x]))));
  }
  for (const m of cones) assert.equal(key(L.precomp(m, [0, 1])), key({ who: m.who, shop: m.shop, city: m.city }));
});

// The functions m : Orders -> Orders that are arrows of cones, for the exercise.
test('arrows between two cones', () => {
  const arrows = (from, to) => [...fns(from.who.length, to.who.length)].filter(f => JSON.stringify(L.precomp(to, f)) === JSON.stringify(from)).length;
  const cone = pairs => L.toCone(L.MATCHES, pairs), mu = cone([0, 3]), same = cone([0, 0]);
  assert.deepEqual([arrows(cone([0, 0, 3]), mu), arrows(cone([0, 0, 0]), same), arrows(cone([0, 1, 3]), mu), arrows(same, mu), arrows(mu, same)], [1, 8, 0, 1, 0]);
});

test('the map marks only things that are drawn', () => {
  for (const [thing, places] of Object.entries(L.THINGS)) for (const [p, [role, hot]] of Object.entries(places)) {
    assert.ok(L.ROLES[role], thing);
    assert.equal(hot.length > 0, role !== 'none', `${thing} in ${p}`);
    for (const id of hot) assert.ok(id in L.DRAW[p].nodes || id in L.DRAW[p].arrows, `${thing}: ${id} in ${p}`);
  }
});
