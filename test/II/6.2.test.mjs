import test from 'node:test';
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import vm from 'node:vm';

const ctx = { window: {}, console };
vm.runInNewContext(readFileSync(new URL('../../src/widgets/II/6.2.js', import.meta.url), 'utf8'), ctx);
const L = ctx.window.CatsLogicII6_2;
const by = id => L.MONOIDS.find(m => m.id === id);
const same = (x, y) => JSON.stringify(x) === JSON.stringify(y);

test('the small monoids are monoids', () => {
  for (const M of L.MONOIDS) for (const x of M.els.keys()) {
    assert.equal(M.mul(M.one, x), x);
    assert.equal(M.mul(x, M.one), x);
    for (const y of M.els.keys()) for (const z of M.els.keys()) assert.equal(M.mul(M.mul(x, y), z), M.mul(x, M.mul(y, z)));
  }
});

test('counts of homomorphisms quoted in the chapter', () => {
  const n = (a, b) => L.homs(by(a), by(b)).length;
  assert.equal(n('and', 'and'), 2);
  assert.equal(n('c2', 'c2'), 2);
  assert.equal(n('c2', 'c3'), 1);
  assert.equal(n('c3', 'c3'), 3);
  assert.equal(n('c2', 'and'), 1);
  assert.equal(L.functions(3, 3).length, 27);
});

test('out of a free monoid: every choice on generators gives one homomorphism', () => {
  for (const N of L.MONOIDS) for (const q of L.functions(2, N.els.length)) {
    for (const u of L.words(3)) for (const v of L.words(3)) assert.equal(L.evalWord(N, q, u + v), N.mul(L.evalWord(N, q, u), L.evalWord(N, q, v)));
    assert.equal(L.evalWord(N, q, 'a'), q[0]);
    assert.equal(L.evalWord(N, q, 'b'), q[1]);
  }
});

test('the round trip gives h back exactly for the homomorphisms', () => {
  const homs = L.FUNS.filter(f => !L.homFailure(f)).map(f => f.id);
  assert.deepEqual([...homs], ['length', 'bs', 'has', 'odd', 'twice']);
  for (const f of L.FUNS) {
    const k = L.rebuild(f.N, f.h);
    assert.equal(L.words(3).every(w => k(w) === f.h(w)), !L.homFailure(f), f.id);
    if (!L.homFailure(f)) for (const u of L.words(4)) for (const v of L.words(4)) assert.equal(f.h(u + v), f.N.mul(f.h(u), f.h(v)));
  }
});

test('the verdicts on the monad laws agree with a search', () => {
  // all lists of depth d over 1, 2 with at most n entries on each level
  const lists = (d, n) => {
    const base = d === 1 ? [1, 2] : lists(d - 1, n); let out = [[]], last = [[]];
    for (let i = 0; i < n; i++) { last = last.flatMap(l => base.map(b => [...l, b])); out = out.concat(last); }
    return out;
  };
  for (const m of L.MONADS) for (const law of ['outside', 'inside', 'square']) {
    const xs = m.kind === 'opt' ? (law === 'square' ? lists(3, 1) : lists(1, 1)) : law === 'square' ? [...lists(3, 1), ...lists(2, 2).flatMap(a => lists(2, 2).map(b => [a, b]))] : lists(1, 3);
    const ok = x => same(...L.routes(m, law, x).map(r => r.at(-1)));
    assert.equal(xs.every(ok), m.holds[law], `${m.id} ${law}`);
    const shown = L.INPUTS[m.kind][law === 'square' ? 'three' : 'one'];
    assert.equal(shown.every(ok), m.holds[law], `${m.id} ${law}: some value on the page must show a failure`);
  }
});

test('Option values are displayed as Option values', () => {
  assert.equal(L.show([[[1]]], 'opt'), 'some (some (some 1))');
  assert.equal(L.show([[[]]], 'opt'), 'some (some none)');
  assert.equal(L.show([[]], 'opt'), 'some none');
  assert.equal(L.show([], 'opt'), 'none');
  assert.equal(L.show([[1, 2], []], 'list'), '[[1, 2], []]');
});

test('state: the mistake is invisible exactly when no state changes, or the inner program ignores it', () => {
  for (const p of [0, 1, 2]) for (const q of [0, 1, 2]) for (const s of [0, 1]) for (const t of [0, 1]) {
    const mm = [[p, s], [q, t]];
    for (const x of [0, 1]) assert.equal(same(L.join(mm)(x), L.wrong(mm)(x)), mm[x][1] === x || mm[x][0] === 2);
  }
});
