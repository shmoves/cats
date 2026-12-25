import test from 'node:test';
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import vm from 'node:vm';

const ctx = { window: {}, document: { querySelectorAll: () => [], addEventListener() {} }, console };
vm.runInNewContext(readFileSync(new URL('../../src/widgets/I/5.1.js', import.meta.url), 'utf8'), ctx);
const L = ctx.window.CatsLogic5_1;
const plain = x => JSON.parse(JSON.stringify(x));

test('the formula for the number of mediating arrows agrees with trying them all', () => {
  for (const nC of [3, 4]) for (const nD of [1, 2, 3]) for (const inj of L.tuples(4, nC)) for (const want of L.tuples(4, nD)) {
    if (nC === 4 && nD === 3 && inj[0] > 1) continue; // enough, and faster
    let n = 0;
    for (const m of L.tuples(nC, nD)) if (inj.every((t, k) => m[t] === want[k])) n++;
    assert.equal(L.mediators(inj, want, nC, nD).count, n);
  }
});

test('exactly one mediator for every challenger, if and only if each point is hit exactly once', () => {
  for (const nC of [3, 4, 5]) for (const inj of L.tuples(4, nC)) {
    const { merged, stray } = L.flaws(inj, nC), universal = [1, 2, 3].every(n => { const r = L.census(inj, nC, n); return r.one === r.demands; });
    assert.equal(universal, !merged.length && !stray.length);
  }
});

test('the numbers quoted in the chapter', () => {
  assert.deepEqual(plain(L.census([0, 1, 2, 3], 4, 2)), { demands: 16, none: 0, one: 16, many: 0 });
  assert.deepEqual(plain(L.census([0, 1, 1, 2], 3, 2)), { demands: 16, none: 8, one: 8, many: 0 });
  assert.deepEqual(plain(L.census([0, 1, 2, 3], 5, 2)), { demands: 16, none: 0, one: 0, many: 16 });
});

test('memory model', () => {
  for (const n of [0, 1, 5, 256, -1]) assert.equal(L.readInt(L.writeInt(n)), n);
  assert.equal(L.readBool(L.writeInt(5)), null);
  assert.equal(L.readBool(L.writeInt(256)), false);
  assert.equal(L.readInt(L.writeBool(L.writeInt(256), true)), 257);
});

test('every order is an order, and the bounds are right', () => {
  for (const { items, leq, name } of L.ORDERS) for (const a of items) {
    assert.ok(leq(a, a), name);
    for (const b of items) { if (a !== b) assert.ok(!(leq(a, b) && leq(b, a)), name); for (const c of items) if (leq(a, b) && leq(b, c)) assert.ok(leq(a, c), name); }
  }
  const best = (k, a, b, up) => L.bounds(L.ORDERS[k], a, b, up).best;
  assert.equal(best(0, '2', '4'), '4');
  assert.equal(best(1, '4', '6'), '12');
  assert.equal(best(1, '4', '6', false), '2');
  assert.equal(best(2, 'a', 'bc'), 'abc');
  assert.equal(best(2, 'ab', 'bc', false), 'b');
  assert.equal(best(3, '"po"', '"pi"', false), '"p"');
  assert.equal(L.bounds(L.ORDERS[3], '"p"', '"q"').candidates.length, 0);
  assert.equal(L.bounds(L.ORDERS[4], 'a', 'b').candidates.length, 2);
  assert.equal(best(4, 'a', 'b'), null);
});
