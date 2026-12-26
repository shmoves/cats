import test from 'node:test';
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import vm from 'node:vm';

const ctx = { window: {}, console };
vm.runInNewContext(readFileSync(new URL('../../src/widgets/III/1.1.js', import.meta.url), 'utf8'), ctx);
const L = ctx.window.CatsLogicIII1_1;
const plain = x => JSON.parse(JSON.stringify(x));

test('building and then evaluating agrees with evaluating the parts, in every algebra', () => {
  for (const k of Object.keys(L.ALGEBRAS)) for (const t of L.TERMS) for (const a of L.PARTS) for (const b of L.PARTS) {
    const r = L.twoWays(k, t, x => (x === 'x' ? a : b));
    assert.equal(r.late, r.early);
  }
});

test('the first monad law, and a worked example of the page', () => {
  assert.equal(L.show(L.subst(L.v('x'), () => L.PARTS[4])), 'v · (u · u)');
  assert.equal(L.show(L.subst(L.TERMS[0], x => (x === 'x' ? L.PARTS[3] : L.v('x')))), '(u · v) · (x · e)');
});

test('moves never change the list of variables, nor the value in a monoid', () => {
  for (const s of L.STARTS) {
    const seen = new Map([[L.show(s), s]]);
    for (const [, t] of seen) for (const q of L.moves(t)) if (!seen.has(L.show(q.result))) seen.set(L.show(q.result), q.result);
    let minus = new Set(), ends = [];
    for (const [, t] of seen) {
      assert.ok(L.forced(s, t));
      for (const [k, A] of Object.entries(L.ALGEBRAS)) {
        const val = L.evaluate(A, x => L.LAWVALUES[k][x], t);
        if (A.monoid) assert.equal(val, L.evaluate(A, x => L.LAWVALUES[k][x], s)); else minus.add(val);
      }
      if (!L.moves(t).some(q => q.law !== 'brackets to the left')) ends.push(L.show(t));
    }
    assert.ok(minus.size > 1, 'subtraction notices the laws');
    assert.deepEqual(ends, ['x · (y · z)']);
  }
});

test('swapping changes the list, and swapping twice restores it', () => {
  for (const s of L.STARTS) assert.ok(L.forced(s, L.swap(L.swap(s))));
  assert.ok(!L.forced(L.STARTS[0], L.swap(L.STARTS[0])));
});

test('if the changed diagonal is a row, the change has a fixed point; checked on all 3 by 3 tables', () => {
  const rows = []; for (let i = 0; i < 27; i++) rows.push([i % 3, Math.floor(i / 3) % 3, Math.floor(i / 9)]);
  for (const { t } of L.CHANGES) {
    let hit = 0;
    for (const a of rows) for (const b of rows) for (const c of rows) {
      const T = [a, b, c], hits = L.rowsEqual(T, L.changed(T, t));
      for (const n of hits) assert.equal(t(T[n][n]), T[n][n]);
      hit += hits.length > 0;
    }
    assert.equal(hit > 0, L.fixedOf(t).length > 0);
  }
  assert.deepEqual(plain(L.CHANGES.map(c => L.fixedOf(c.t))), [[], [2], [2], [0, 1, 2]]);
});

test('the advice in the diagonal widget works', () => {
  for (const { t } of L.CHANGES) {
    const fix = L.fixedOf(t); if (!fix.length) continue;
    const T = [[0, 1, 2, 0], [1, 1, 0, 2], [2, 0, 0, 1], [0, 0, 1, 2]];
    T[0][0] = fix[0]; T[0] = L.changed(T, t);
    assert.ok(L.rowsEqual(T, L.changed(T, t)).includes(0));
  }
});

test('which paths of the diagram agree', () => {
  const all = [[]]; for (const p of all) for (const [id, a] of Object.entries(L.ARROWS)) if (a.from === L.endOf(p)) all.push([...p, id]);
  assert.equal(all.length, 12);
  for (const p of all) for (const q of all) {
    if (L.endOf(p) !== L.endOf(q)) continue;
    const mirrored = x => x.includes('mir'), equal = L.agree(p, q).length === 0;
    assert.equal(equal, L.endOf(p) === 'N' || mirrored(p) === mirrored(q), `${p} / ${q}`);
  }
  assert.equal(L.code(['letX', 'map', 'lenY']), 'List.length (List.map f (letters t))');
  assert.equal(L.formula(['letX', 'map']), 'map f ∘ letters');
});
