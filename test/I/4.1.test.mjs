import test from 'node:test';
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import vm from 'node:vm';

const ctx = { window: {}, document: { querySelectorAll: () => [], addEventListener() {} }, console };
for (const f of ['widgets.js', 'widgets/I/4.1.js']) vm.runInNewContext(readFileSync(new URL('../../src/' + f, import.meta.url), 'utf8'), ctx);
const B = ctx.window.CatsLogic, L = ctx.window.CatsLogic4_1;
const get = part => L.CATEGORIES.find(c => c.name.includes(part));
const both = part => [L.winners(get(part), 'in').join(' '), L.winners(get(part), 'out').join(' ')];

test('table categories satisfy the laws, and the order is reflexive and transitive', () => {
  for (const c of L.CATEGORIES.filter(c => c.table)) assert.equal(B.category(c).lawErrors().join(), '', c.name);
  const D = get('Divisors'), names = D.objects.map(o => o[0]);
  for (const a of names) {
    assert.equal(D.hom(a, a).length, 1);
    for (const b of names) for (const c of names) if (D.hom(a, b).length && D.hom(b, c).length) assert.equal(D.hom(a, c).length, 1);
  }
});

test('terminal and initial objects of every category', () => {
  assert.deepEqual(both('Four sets'), ['{a} {*}', '∅']);
  assert.deepEqual(both('Divisors'), ['12', '1']);
  assert.deepEqual(both('fork'), ['', 'A']);
  assert.deepEqual(both('Two tops'), ['B C', 'A']);
  assert.deepEqual(both('parallel'), ['', '']);
  assert.deepEqual(both('loop'), ['', 'A']);
  assert.deepEqual(both('Partial'), ['∅', '∅']);
});

test('function counts are m^n, and (m+1)^n for partial functions', () => {
  assert.equal(get('Four sets').hom('{0,1}', '{0,1}').length, 4);
  assert.equal(get('Four sets').hom('∅', '{0,1}').length, 1);
  assert.equal(get('Four sets').hom('{0,1}', '∅').length, 0);
  assert.equal(get('Partial').hom('{0,1}', '{0,1}').length, 9);
  assert.equal(get('Partial').hom('{0,1}', '∅').length, 1);
});

test('reversing swaps terminal and initial, and twice changes nothing', () => {
  for (const C of L.CATEGORIES) {
    const O = L.opposite(C);
    assert.equal(L.winners(O, 'in').join(), L.winners(C, 'out').join(), C.name);
    assert.equal(L.winners(O, 'out').join(), L.winners(C, 'in').join(), C.name);
    for (const [X] of C.objects) for (const [Y] of C.objects) assert.equal(L.opposite(O).hom(X, Y).join(), C.hom(X, Y).join());
  }
});

test('independent choices of isomorphism agree in n! of (n!)² cases', () => {
  for (const [n, k] of [[0, 1], [1, 1], [2, 2], [3, 6]]) {
    const all = L.isos(n);
    assert.equal(all.length, k);
    let good = 0;
    for (const p of all) for (const q of all) good += L.roundTrip(p, q).every((v, i) => v === i);
    assert.equal(good, k);
  }
});

test('walks compose to functions between the right sets', () => {
  assert.equal(L.walk(2, 0, Math.random), null);
  const seen = { 1: new Set(), 2: new Set() };
  for (let i = 0; i < 2000; i++) for (const m of [1, 2]) {
    const w = L.walk(2, m, Math.random);
    assert.equal(w.sizes.length, w.steps.length + 1);
    w.steps.forEach((f, j) => { assert.equal(f.length, w.sizes[j]); assert.ok(f.every(t => t >= 0 && t < w.sizes[j + 1])); });
    assert.equal(w.composite.length, 2);
    seen[m].add(w.composite.join());
  }
  assert.equal(seen[1].size, 1);
  assert.equal(seen[2].size, 4);
  assert.equal(L.walk(0, 2, Math.random).composite.length, 0);
  assert.equal(L.walk(0, 0, Math.random).composite.length, 0);
});
