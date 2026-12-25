import test from 'node:test';
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import vm from 'node:vm';

const ctx = { window: {}, document: { querySelectorAll: () => [], addEventListener() {} }, console };
for (const f of ['../../src/widgets.js', '../../src/widgets/I/2.2.js']) vm.runInNewContext(readFileSync(new URL(f, import.meta.url), 'utf8'), ctx);
const L = ctx.window.CatsLogic, M = ctx.window.CatsLogic2_2;

test('injective = not fooled by any test object, and one point already decides', () => {
  for (const nB of [1, 2, 3, 4]) for (const f of L.functions(3, nB)) {
    assert.equal(M.monoCount(f, 0).fooled, 0);
    for (const nC of [1, 2, 3]) assert.equal(M.monoCount(f, nC).fooled === 0, M.isInjective(f), `${f} at ${nC}`);
  }
});

test('number of arrows and pairs', () => {
  assert.deepEqual({ ...M.monoCount([0, 0, 2], 1) }, { arrows: 3, distinct: 3, fooled: 1 });
  assert.deepEqual({ ...M.monoCount([0, 0, 2], 0) }, { arrows: 1, distinct: 0, fooled: 0 });
});

test('comparing two probes point by point', () => {
  const f = [0, 0, 2];
  assert.deepEqual([...M.comparePoints(f, [0, 0, 0], [0, 1, 2])], ['same', 'fooled', 'noticed']);
});

test('functions between the simple types: target size to the power of source size', () => {
  const T = M.TYPES;
  for (const s in T) for (const t in T) {
    const n = M.count(s, t);
    assert.equal(n, T[t].length ** T[s].length, `${s} to ${t}`);
    const why = M.why(s, t);
    if (!n) assert.match(why, /no function at all/);
    else if (n === 1) assert.match(why, /only one way|exactly one function/);
    else if (T[s].length === 1) assert.match(why, /as many functions as values/);
    else assert.ok(why.includes(`= ${n}.`), why);
  }
});

test('Lean code of a completed form', () => {
  assert.equal(M.lean('Empty', [], 'Bool'), 'fun v => nomatch v');
  assert.equal(M.lean('Unit', [0], 'Unit'), 'fun () => ()');
  assert.equal(M.lean('Bool', [2, 0], 'Color'), 'fun | .true => .blue | .false => .red');
});
