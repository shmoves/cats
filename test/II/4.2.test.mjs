import test from 'node:test';
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import vm from 'node:vm';

const ctx = { window: {}, document: { querySelectorAll: () => [], addEventListener() {} }, console, structuredClone };
vm.createContext(ctx);
for (const f of ['widgets.js', 'widgets/II/4.2.js']) vm.runInContext(readFileSync(new URL(`../../src/${f}`, import.meta.url), 'utf8'), ctx);
const L = ctx.window.CatsLogic4_2, plain = x => JSON.parse(JSON.stringify(x));

test('flights: as many natural families as flights', () => {
  for (const m of Object.values(L.MAPS)) {
    assert.equal(L.flightCount(m, 'E').natural, m.flights.length);
    assert.equal(L.flightCount(m, 'V').natural, m.cities.length);
  }
  assert.deepEqual(plain(L.flightCount(L.MAPS['Three flights'], 'E')), { families: 27, natural: 3 });
});

test('the presets are categories and functors', () => {
  for (const k of Object.keys(L.PRESETS)) { assert.deepEqual(plain(L.cat(k).lawErrors()), [], k); assert.ok(L.lawful(k), k); }
});

test('Yoneda by brute force, for every preset and every object', () => {
  for (const [k, P] of Object.entries(L.PRESETS)) for (const [a] of P.objects) {
    assert.equal(L.count(k, a).natural, P.sets[a].length, `${k}, ${a}`);
    P.sets[a].forEach((_, q) => { const fam = L.flood(k, a, q); assert.equal(fam['id' + a], q); assert.equal(L.broken(k, a, fam).length, 0); });
  }
});

test('counts quoted in the chapter', () => {
  assert.deepEqual(plain(L.count('The button, swapping', '•')), { families: 4, natural: 2 });
  assert.deepEqual(plain(L.count('A chain', 'a')), { families: 12, natural: 3 });
  assert.deepEqual(plain(L.count('Turning by a third', '•')), { families: 64, natural: 4 });
});

test('changing one value of a natural family breaks it, unless nothing else depends on it', () => {
  const fam = { ...L.flood('A chain', 'a', 0), f: 1 };
  assert.deepEqual(plain(L.broken('A chain', 'a', fam)).map(b => [b.g, b.h]), [['f', 'ida']]);
});

test('id is always enough, the other questions are not', () => {
  for (const [F, H] of Object.entries(L.HIDERS)) H.values.forEach((_, i) => assert.equal(L.left(F, i, ['id']).length, 1));
  assert.equal(L.left('list', 0, ['unit']).length, 1);
  assert.equal(L.left('list', 5, ['unit']).length, 9);
  // green and blue look alike to every question except id
  assert.equal(L.left('plain', 1, ['unit', 'red', 'long']).length, 2);
});

test('uniform functions (A → r) → r among all of them, for two elements', () => {
  // All functions from the 4 functions k : {0,1} → {0,1} to {0,1} that commute with every m : {0,1} → {0,1}.
  const fns = [...ctx.window.CatsLogic.functions(2, 2)], idx = k => fns.findIndex(f => f.join() === k.join());
  const all = [...ctx.window.CatsLogic.functions(4, 2)];
  const good = all.filter(c => fns.every(m => fns.every((k, i) => m[c[i]] === c[idx(k.map(v => m[v]))])));
  assert.equal(all.length, 16);
  assert.equal(good.length, 2);
});

test('exercise: a map that breaks composition breaks the spread family', () => {
  // Arrows 0, 1, 2 with addition modulo 3; arrow 0 does nothing, the others swap two points.
  const F = (g, v) => (g ? 1 - v : v), al = h => F(h, 0), bad = [];
  for (const g of [0, 1, 2]) for (const h of [0, 1, 2]) if (al((g + h) % 3) !== F(g, al(h))) bad.push([g, h]);
  assert.deepEqual(bad, [[1, 1], [2, 2]]);
});
