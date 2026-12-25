import test from 'node:test';
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import vm from 'node:vm';

const ctx = { window: {}, document: { querySelectorAll: () => [], addEventListener() {} }, console, structuredClone };
for (const f of ['../../src/widgets.js', '../../src/widgets/I/6.1.js']) vm.runInNewContext(readFileSync(new URL(f, import.meta.url), 'utf8'), ctx);
const L = ctx.window.CatsLogic6_1, S = L.source, T = L.target;
const count = (c, d) => L.functors(S[c], T[d]).length;

test('every built-in category satisfies the category laws, on both sides', () => {
  for (const side of [S, T]) for (const c of Object.values(side)) assert.equal(c.lawErrors().join(), '', c.name);
});

test('counting functors out of the smallest shapes, as in the exercise on pictures', () => {
  assert.equal(count('one', 'triangle'), 3);      // objects
  assert.equal(count('dots', 'triangle'), 9);     // pairs of objects
  assert.equal(count('arrow', 'triangle'), 6);    // arrows, identities included
  assert.equal(count('iso', 'triangle'), 3);      // isomorphisms
  assert.equal(count('triangle', 'triangle'), 10); // composable pairs
});

test('two-arrow monoids: which laws hold', () => {
  const laws = (c, d) => [...L.typed(S[c], T[d])].map(F => {
    const r = L.check(S[c], T[d], F);
    return `${F.arr.ida},${F.arr.f}:${r.ids.length ? '-' : 'i'}${r.bad.length ? '-' : 'c'}`;
  }).sort().join(' ');
  assert.equal(laws('z2', 'idem'), 'idX,idX:ic idX,p:i- p,idX:-- p,p:-c');
  assert.equal(laws('idem', 'idem'), 'idX,idX:ic idX,p:ic p,idX:-- p,p:-c');
});

test('types force the laws exactly when the target is thin; census numbers used in the text', () => {
  const n = (c, d) => { const r = L.census(S[c], T[d]); return [r.objectMaps, r.extend, r.several, r.all, r.lawful].join(); };
  assert.equal(n('triangle', 'triangle'), '27,10,0,10,10');
  assert.equal(n('arrow', 'dots'), '4,2,0,2,2');
  assert.equal(n('arrow', 'pair'), '4,3,1,4,4');
  assert.equal(n('triangle', 'extra'), '27,10,2,17,12');
});

test('all sixteen combinations of the four properties occur', () => {
  for (let m = 0; m < 16; m++) {
    const want = [8, 4, 2, 1].map(b => !!(m & b));
    const e = L.find(want)[0];
    assert.ok(e, String(want));
    const p = L.props(S[e.c], T[e.d], e.F);
    assert.deepEqual([p.injObj, p.surjObj, p.faithful, p.full], want);
  }
});

test('functors preserve isomorphisms', () => {
  for (const C of Object.values(S)) for (const D of Object.values(T)) for (const F of L.functors(C, D))
    for (const a of C.arrows) if (C.inverse(a.name)) assert.ok(D.inverse(F.arr[a.name]));
});

test('variants of fmap for Option', () => {
  const facts = (none, some) => {
    const rule = { none, some }, ok = rows => rows.every(r => r.ok);
    return `${ok(L.optionRows(rule)) ? 'i' : '-'}${L.CHAINS.every(c => ok(L.optionRows(rule, c))) ? 'c' : '-'}`;
  };
  assert.equal(['none', 'zero', 'sly'].map(n => facts(n, 'apply') + ' ' + facts(n, 'drop')).join(' | '), 'ic -c | -- -- | i- --');
});
