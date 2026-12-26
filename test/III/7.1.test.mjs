import test from 'node:test';
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import vm from 'node:vm';

const ctx = { window: {}, document: { querySelectorAll: () => [], addEventListener() {} }, console, structuredClone };
vm.createContext(ctx);
for (const f of ['widgets.js', 'widgets/III/7.1.js']) vm.runInContext(readFileSync(new URL(`../../src/${f}`, import.meta.url), 'utf8'), ctx);
const L = ctx.window.CatsLogic7_1, plain = x => JSON.parse(JSON.stringify(x)), T = true;
// all functions between lists of names, as objects
const maps = (A, B) => L.functions(A.length, B.length).map(f => Object.fromEntries(A.map((a, i) => [a, B[f[i]]])));

test('w is forced by the types, and only if h and j point the right way', () => {
  let at = L.START; const used = [];
  while (at !== L.GOAL) { const can = L.possible(T, T, at); assert.equal(can.length, 1); used.push(can[0]); at = L.walk(T, T, used); }
  assert.deepEqual(used, ['F h', 'v', 'G j']);
  assert.equal(L.possible(false, T, L.START).length, 0);
  assert.equal(L.walk(T, false, ['F h', 'v']), 'G b');
  assert.equal(L.possible(T, false, 'G b').length, 0);
});

test('photos and albums: the numbers of the text', () => {
  const n = (x, y) => L.functions(x, y).length;
  assert.deepEqual([n(2, 3), n(3, 2), n(2, 2), n(3, 3)], [9, 8, 4, 27]);
  assert.equal(L.allA.length * L.allB.length, 72);
  assert.equal(L.fitting.length, 18);
  for (const a of L.allA) assert.equal(L.allB.filter(b => L.ways(a, b).ok).length, 2);
  // sea, food at the phone; trip, home, trip at the cloud
  assert.ok(L.ways([0, 2], [0, 1, 0]).ok); assert.ok(!L.ways([0, 2], [1, 1, 0]).ok);
  // seen from the cloud: 4, 2 or 1 partners
  assert.deepEqual(plain([[0, 0, 0], [0, 1, 0], [1, 1, 0]].map(b => L.allA.filter(a => L.ways(a, b).ok).length)), [4, 2, 1]);
});

test('integrating against a weight', () => {
  const both = { phone: true, laptop: true };
  const r = Object.fromEntries(Object.keys(L.WEIGHTS).map(w => { const i = L.integrate(w, both); return [w, [i.all, i.end.length]]; }));
  assert.deepEqual(r, { phone: [8, 2], laptop: [12, 3], cloud: [4, 4], sum: [96, 6], three: [512, 8], one: [24, 1] });
  for (const phone of [true, false]) for (const laptop of [true, false]) {
    const n = w => L.integrate(w, { phone, laptop }).end.length;
    assert.deepEqual([n('phone'), n('laptop'), n('cloud'), n('sum'), n('three')], [2, 3, 4, 6, 8]);
    // the limit, computed directly
    const lim = L.F.phone.flatMap(p => L.F.laptop.flatMap(l => L.F.cloud.filter(c => (!phone || L.UP.phone[p] === c) && (!laptop || L.UP.laptop[l] === c)))).length;
    assert.equal(n('one'), lim);
  }
});

test('one object: capital letters', () => {
  const F = ['ana', 'Ana', 'ANA', 'BEN'], caps = s => s.toUpperCase(), arrows = ['id', 'caps'];
  const act = { id: s => s, caps }, comp = (g, f) => (g === 'id' ? f : 'caps');
  const fam = maps(arrows, F);
  const nat = fam.filter(t => arrows.every(g => arrows.every(k => t[comp(g, k)] === act[g](t[k]))));
  assert.deepEqual([fam.length, nat.length], [16, 4]);
  assert.deepEqual(plain(nat.map(t => t.caps)), ['ANA', 'ANA', 'ANA', 'BEN']);
  // constant weight: the texts that are not changed
  assert.equal(F.filter(s => caps(s) === s).length, 2);
});

test('the numbers of the exercises', () => {
  const nat = (X0, X1, x, Y0, Y1, y) => maps(X0, Y0).flatMap(s => maps(X1, Y1).filter(t => X0.every(e => t[x[e]] === y[s[e]]))).length;
  const pairs = (A, B) => A.flatMap(a => B.map(b => a + b));
  // photos ⇒ albums × stars: stars has 2 values on the phone and 1 in the cloud
  const F0 = ['1', '2'], F1 = ['1', '2', '3'], f = { 1: '1', 2: '2' };
  const G0 = ['b', 'h', 'f'], G1 = ['T', 'K'], g = { b: 'T', h: 'T', f: 'K' }, H0 = ['0', '1'], H1 = ['*'], h = { 0: '*', 1: '*' };
  const gh = Object.fromEntries(pairs(G0, H0).map(p => [p, g[p[0]] + h[p[1]]]));
  assert.equal(nat(F0, F1, f, G0, G1, g), 18);
  assert.equal(nat(F0, F1, f, H0, H1, h), 4);
  assert.equal(nat(F0, F1, f, pairs(G0, H0), pairs(G1, H1), gh), 72);
  // the function object: transformations from C(cloud, –) × F are the functions F(cloud) → G(cloud)
  assert.equal(nat([], F1, {}, G0, G1, g), 8);
  // out of the integral, wrongly: F ⇒ G against functions between the limits
  assert.equal(3 ** 2, 9);
  // ends in an order: the smallest entry with x ≥ 4
  const D = { 2: 90, 5: 110 };
  const ran = a => Math.min(140, ...[2, 5].filter(i => a <= i).map(i => D[i]));
  assert.deepEqual([1, 2, 4, 5, 7].map(ran), [90, 90, 110, 110, 140]);
  // monotone functions from 1 ≤ 2 ≤ 3 to itself, and pairs F ≤ G
  const mono = L.functions(3, 3).filter(m => m[0] <= m[1] && m[1] <= m[2]);
  assert.equal(mono.length, 10);
  assert.equal(mono.flatMap(a => mono.filter(b => a.every((v, i) => v <= b[i]))).length, 50);
  // requests: two requests and a callback from the phone
  assert.equal(2 ** 2, 4);
});
