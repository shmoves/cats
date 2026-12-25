import test from 'node:test';
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import vm from 'node:vm';

const ctx = { window: {}, console };
vm.runInNewContext(readFileSync(new URL('../../src/widgets/II/3.2.js', import.meta.url), 'utf8'), ctx);
const L = ctx.window.CatsLogicII3_2;
const count = (...on) => L.classes(Object.fromEntries(on.map(k => [k, true]))).length;

test('how many elements are left after each choice of equations', () => {
  assert.equal(L.EXPRS.length, 66);
  assert.equal(count(), 66);
  assert.equal(count('unit'), 1 + 2 + 4 + 16);
  assert.equal(count('assoc'), 3 + 9 + 27);
  assert.equal(count('unit', 'assoc'), 1 + 2 + 4 + 8);
  assert.equal(count('unit', 'assoc', 'comm'), 1 + 2 + 3 + 4);
  assert.equal(count('unit', 'assoc', 'idem'), 7);
  assert.equal(count('unit', 'assoc', 'comm', 'idem'), 4);
  assert.equal(count('unit', 'assoc', 'glue'), 4);
  assert.equal(count('unit', 'assoc', 'glue', 'comm'), 4);
  assert.equal(count('unit', 'assoc', 'glue', 'idem'), 2);
});

test('every normal form respects the operation: the classes really form a quotient', () => {
  // If s ~ s' and t ~ t', then s·t ~ s'·t'. Checked for all expressions with at most two letters.
  const small = L.EXPRS.filter(t => typeof t === 'string' || t.every(x => typeof x === 'string'));
  for (let c = 0; c < 8; c++) {
    const laws = { unit: true, assoc: true, comm: !!(c & 1), idem: !!(c & 2), glue: !!(c & 4) }, seen = {};
    for (const s of small) for (const t of small) {
      const k = L.normal(s, laws) + '|' + L.normal(t, laws), v = L.normal([s, t], laws);
      assert.equal(seen[k] ??= v, v);
    }
  }
});

test('the monoids of the fold lab satisfy the laws', () => {
  for (const M of L.MONOIDS) for (const x of M.opts) {
    assert.equal(M.mul(M.one, x), x);
    assert.equal(M.mul(x, M.one), x);
    for (const y of M.opts) for (const z of M.opts) assert.equal(M.mul(M.mul(x, y), z), M.mul(x, M.mul(y, z)));
  }
});

test('fold is a homomorphism, and the verdicts on gluing and missing are right', () => {
  assert.equal(L.words(3).length, 15);
  for (const M of L.MONOIDS) for (const a of M.opts) for (const b of M.opts) {
    const q = [a, b];
    assert.equal(L.fold(M, q, 'a'), a);
    for (const u of L.words(3)) for (const v of L.words(3)) assert.equal(L.fold(M, q, u + v), M.mul(L.fold(M, q, u), L.fold(M, q, v)));
    // glued: visible among short words, or not at all up to length 7
    const n = L.injective(M, q) ? 7 : 3, f = L.fibres(M, q, n);
    assert.equal(f.every(x => x.words.length === 1), L.injective(M, q), `${M.id} ${q}`);
    const miss = L.missed(M, q), hit = L.words(7).map(w => L.fold(M, q, w));
    if (miss !== null) assert.ok(!hit.includes(miss), `${M.id} ${q} hits ${miss}`);
    else for (const v of M.all ?? (M.id === 'add' ? [0, 1, 2, 3, 4, 5, 6, 7] : ['', 'x', 'y', 'xx', 'xy', 'yx', 'yy'])) assert.ok(hit.includes(v), `${M.id} ${q} misses ${v}`);
  }
});

test('the table of candidates, recounted by brute force', () => {
  const word = { mul: (x, y) => x + y, one: '' };
  const ws = l => { let out = [''], last = ['']; for (let i = 0; i < 2; i++) { last = last.flatMap(w => l.map(c => w + c)); out = out.concat(last); } return out; };
  const T = [
    { ...word, p: ['a', 'b'], some: ws(['a', 'b']) },
    { ...word, p: ['a', 'b'], some: ws(['a', 'b', 'c']) },
    { mul: (x, y) => [0, 1].map(i => +x.split(',')[i] + +y.split(',')[i]).join(), one: '0,0', p: ['1,0', '0,1'], some: ['0,0', '1,0', '0,1', '1,1', '2,0', '0,2'] },
    { mul: (x, y) => x + y, one: 0, p: [1, 1], some: [0, 1, 2, 3] },
    { mul: () => 'e', one: 'e', p: ['e', 'e'], some: ['e'] },
    { ...word, p: ['aa', 'b'], some: ws(['a', 'b']) },
  ];
  // Sources, by generators and equations. A homomorphism is a choice of images that respects the equations.
  const S = [
    { gens: 'ab', p: ['a', 'b'], eqs: [] },
    { gens: 'abc', p: ['a', 'b'], eqs: [] },
    { gens: 'ab', p: ['a', 'b'], eqs: [['ab', 'ba']] },
    { gens: 'a', p: ['a', 'a'], eqs: [] },
    { gens: '', p: ['', ''], eqs: [] },
    { gens: 'ab', p: ['aa', 'b'], eqs: [] },
  ];
  S.forEach((s, i) => T.forEach((t, j) => {
    let maps = [{}], n = 0;
    for (const g of s.gens) maps = maps.flatMap(m => t.some.map(v => ({ ...m, [g]: v })));
    for (const m of maps) {
      const h = w => [...w].reduce((r, c) => t.mul(r, m[c]), t.one);
      if (s.eqs.every(([x, y]) => h(x) === h(y)) && s.p.every((w, k) => h(w) === t.p[k])) n++;
    }
    assert.equal(n > 1 ? '∞' : String(n), L.HOMS[i][j], `${i} to ${j}: ${n}`);
    assert.ok(L.reason(i, j).includes({ 0: 'None', 1: 'Exactly one', '∞': 'Infinitely many' }[L.HOMS[i][j]]));
  }));
});
