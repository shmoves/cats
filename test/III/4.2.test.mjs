import test from 'node:test';
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import vm from 'node:vm';

const ctx = { window: {}, console };
vm.runInNewContext(readFileSync(new URL('../../src/widgets/III/4.2.js', import.meta.url), 'utf8'), ctx);
const L = ctx.window.CatsLogicIII4_2;
const plain = x => JSON.parse(JSON.stringify(x));
const cuttings = n => Array.from({ length: 3 ** (n + 1) }, (_, c) => Array.from({ length: n + 1 }, (_, i) => Math.floor(c / 3 ** i) % 3));
const letters = n => ['x', 'y', 'z', 'w'].slice(0, n);

test('every cutting flattens to the list it came from', () => {
  for (const n of [1, 2, 3, 4]) for (const c of cuttings(n)) assert.deepEqual(plain(L.cut(letters(n), c).flat()), letters(n));
  assert.deepEqual(plain(L.cut(['x'], [1, 0])), [[], ['x']]);
  assert.deepEqual(plain(L.cut(['x', 'y', 'z'], [0, 0, 1, 0])), [['x', 'y'], ['z']]);
  assert.deepEqual(plain(L.cut(['x', 'y'], [0, 2, 0])), [['x'], [], ['y']]);
});

test('the three laws are read off the cuttings in the chapter', () => {
  const eq = (n, a, b) => [L.inside(L.cut(letters(n), a)), L.inside(L.cut(letters(n), b))];
  assert.equal(L.nameOf(...eq(1, [1, 0], [0, 0])), 'the left unit law');
  assert.equal(L.nameOf(...eq(1, [0, 1], [0, 0])), 'the right unit law');
  assert.equal(L.nameOf(...eq(3, [0, 0, 1, 0], [0, 1, 0, 0])), 'associativity');
  assert.deepEqual(eq(4, [0, 0, 1, 0, 0], [0, 1, 0, 0, 0]), ['(x · y) · (z · w)', 'x · σ[y, z, w]']);
  assert.equal(L.value(['e', 'σ[x, y, z]']), 'e · σ[x, y, z]');
});

test('lawful evaluators survive every cutting, the others are refuted by some cutting', () => {
  for (const t of L.TESTS) {
    for (const l of letters(4)) assert.equal(t.f([t.vals[l]]), t.vals[l], `${t.id} is honest`);
    let ok = true;
    for (const n of [1, 2, 3, 4]) for (const c of cuttings(n)) ok &&= L.same(L.run(t, L.cut(letters(n), c)), L.flat(t, letters(n)));
    assert.equal(ok, t.lawful, t.id);
  }
});

test('numbers of algebras on three elements', () => {
  const n = id => L.lawful(L.MONADS[id]).length;
  assert.equal(n('option'), 3);    // a chosen element
  assert.equal(n('writer'), 4);    // functions f with f ∘ f = id
  assert.equal(n('sets'), 6);      // the orders p ≤ q ≤ r, in any arrangement
  for (const m of Object.values(L.MONADS)) {
    assert.ok(!L.unitFailure(m, m.good) && !L.multFailure(m, m.good));
    assert.ok(L.unitFailure(m, m.bad) || L.multFailure(m, m.bad));
    for (const s of L.lawful(m)) assert.doesNotMatch(m.say(s), /undefined/);
    assert.equal(m.ttx.length, m.name === 'finite sets' ? 256 : m.name === 'Option' ? 5 : 12);
  }
  assert.match(L.MONADS.sets.say(L.MONADS.sets.good), /p ≤ q ≤ r/);
});

test('in every lawful algebra of finite sets, σ takes the greatest member of the described order', () => {
  const m = L.MONADS.sets;
  for (const s of L.lawful(m)) {
    const order = m.say(s).match(/order (.) ≤ (.) ≤ (.),/).slice(1).map(x => L.X.indexOf(x));
    for (let set = 1; set < 8; set++) assert.equal(s[set], order.filter(i => set >> i & 1).at(-1));
    assert.equal(s[0], order[0]);
  }
});

test('which evaluator obeys which law, and some shown value refutes each broken one', () => {
  const lists = (base, n) => { let out = [[]], last = [[]]; for (let i = 0; i < n; i++) { last = last.flatMap(l => base.map(b => [...l, b])); out = out.concat(last); } return out; };
  const nested = lists(lists([0, 1, 2], 2), 2);
  for (const e of L.EVALS) {
    const sq = x => e.f(x.flat()) === e.f(x.map(y => e.f(y)));
    assert.equal(nested.every(sq), e.mult, e.id); assert.equal(L.NESTED.every(sq), e.mult, e.id);
    const wr = x => e.f([x]) === x;
    assert.equal([0, 1, 2, 3, 4].every(wr), e.unit, e.id); assert.equal(L.PLAIN.every(wr), e.unit, e.id);
  }
});
