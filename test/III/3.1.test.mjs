import test from 'node:test';
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import vm from 'node:vm';

const ctx = { window: {}, document: { querySelectorAll: () => [], addEventListener() {} }, console, structuredClone };
for (const f of ['strings.js', 'widgets.js', 'widgets/III/3.1.js']) vm.runInNewContext(readFileSync(new URL(`../../src/${f}`, import.meta.url), 'utf8'), ctx);
const L = ctx.window.CatsLogicIII3_1, { render } = ctx.window.CatsStrings;
const same = (a, b, m) => assert.equal(JSON.stringify(a), JSON.stringify(b), m);
const lists = (n, max) => { let out = [[]], last = [[]]; for (let i = 0; i < n; i++) { last = last.flatMap(l => Array.from({ length: max }, (_, x) => [...l, x])); out = out.concat(last); } return out; };

test('the table of partners agrees with a search and with the text', () => {
  const pool = [...lists(3, 8), [-3, 12, 5], [20, -1]];
  for (const f of L.FAMS) for (const h of L.HS) {
    const bad = L.breaker(f, h);
    assert.equal(pool.some(xs => !L.agree(f, h, xs)), !!bad, `${f.id} ${h.id}`);
    if (bad) assert.ok(L.LISTS.some(xs => !L.agree(f, h, xs)), `a listed list breaks ${f.id} ${h.id}`);
    if (f.natural) assert.equal(bad, null);
  }
  const good = id => L.HS.filter(h => !L.breaker(L.FAMS.find(f => f.id === id), h)).map(h => h.id).join();
  assert.equal(good('sort'), 'inc,dbl,five');
  assert.equal(good('nodup'), 'inc,dbl,neg');
  assert.equal(good('small'), '');
});

test('the snakes are straight for every start with the right cup, and for some start not with a careless one', () => {
  for (const s of ['R', 'L']) {
    assert.match(render(L.SNAKES[s].pic), /<svg/);
    for (const A of L.ADJ) A.cups.forEach((c, i) => {
      const res = A[s].starts.map((_, v) => L.scan(A.id, s, i, v));
      for (const r of res) for (const v of r.vals) assert.ok(!/undefined|NaN|object/.test(L.text(v)), L.text(v));
      if (c.good) assert.ok(res.every(r => r.straight), `${A.id} ${s}`);
      else { assert.ok(!res[0].straight, `${A.id} ${s} ${i}`); assert.ok(c.fail[s]); }
    });
  }
  same(L.scan('free', 'L', 1, 0).vals, [[1, 2], [[1, 1], [2, 2]], [1, 1, 2, 2]]);
  assert.equal(L.scan('free', 'R', 1, 0).vals[2], 14);
  same(L.scan('cur', 'L', 1, 0).vals[2], { pair: [3, 0] });
  const u = L.scan('cur', 'R', 1, 0); assert.equal(L.text(u.vals[2]), 's ↦ 0'); assert.equal(u.vals[2].fn(5), 0);
});

// All pictures with at most k dots on top of a start.
const all = (S, k) => { let out = [[]], last = [[]]; for (let i = 0; i < k; i++) { last = last.flatMap(ds => { const w = L.words(S.word, ds).at(-1); return [...L.cupPlaces(w, S.right).map(p => ['∪', p]), ...L.capPlaces(w).map(p => ['∩', p])].map(d => [...ds, d]); }); out = out.concat(last); } return out; };

test('moves are legal and keep ends and connections; tidy pictures have all caps below all cups', () => {
  for (const S of L.STARTS) for (const ds of all(S, 5)) {
    const top = L.words(S.word, ds).at(-1), conns = L.connections(S.word, ds);
    for (const c of conns) assert.equal(c.length, 2);      // no loops, every string has two ends
    const m = L.move(ds);
    if (m) {
      assert.equal(L.words(S.word, m.dots).at(-1), top);
      same(L.connections(S.word, m.dots), conns);
      if (S.word || m.dots.length) render(L.picture(S.word, m.dots));
    }
    const t = L.tidy(ds).dots.map(d => d[0]).join('');
    assert.match(t, /^∩*∪*$/);
  }
});

test('equal connections give the same tidy picture up to sliding: equal numbers of dots', () => {
  for (const S of L.STARTS) {
    const seen = new Map();
    for (const ds of all(S, 5)) { const key = JSON.stringify(L.connections(S.word, ds)), t = L.tidy(ds).dots.length; if (seen.has(key)) assert.equal(seen.get(key), t); else seen.set(key, t); }
  }
});

test('pictures from T^m to T^n are counted by monotone functions (exercise "count")', () => {
  const mono = (m, n) => { let fs = [[]]; for (let i = 0; i < m; i++) fs = fs.flatMap(f => Array.from({ length: n }, (_, j) => j).filter(j => !f.length || j >= f.at(-1)).map(j => [...f, j])); return fs.length; };
  for (const m of [0, 1, 2]) {
    const S = { word: 'RL'.repeat(m), right: 'C' }, found = {};
    for (const ds of all(S, 5)) { const top = L.words(S.word, ds).at(-1); (found[top] ??= new Set()).add(JSON.stringify(L.connections(S.word, ds))); }
    for (const n of [0, 1, 2]) assert.equal(found['RL'.repeat(n)]?.size ?? 0, mono(m, n), `${m} -> ${n}`);
  }
});

test('exercise "legal": one snake for L, one for R, two pictures for R L', () => {
  const n = (word, right) => all({ word, right }, 2).filter(ds => ds.map(d => d[0]).join('') === '∪∩').length;
  assert.deepEqual([n('L', 'C'), n('R', 'D'), n('RL', 'C')], [1, 1, 2]);
});
