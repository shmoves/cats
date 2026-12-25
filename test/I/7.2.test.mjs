import test from 'node:test';
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import vm from 'node:vm';

const ctx = { window: {}, document: { querySelectorAll: () => [], addEventListener() {} }, console };
vm.createContext(ctx);
for (const f of ['widgets.js', 'widgets/I/7.2.js']) vm.runInContext(readFileSync(new URL(`../../src/${f}`, import.meta.url), 'utf8'), ctx);
const L = ctx.window.CatsLogic7_2;
const str = JSON.stringify;

test('both moves are bijections between the right types', () => {
  for (const kind of ['honest', 'strange']) for (const [a, b, c] of L.bits(3)) {
    assert.equal(str(L.BACK[kind](L.MOVES[kind]([[a, b], c]))), str([[a, b], c]));
    assert.equal(str(L.MOVES[kind](L.BACK[kind]([a, [b, c]]))), str([a, [b, c]]));
  }
});

test('the honest move satisfies the pentagon, the strange one does not', () => {
  assert.equal(L.failures('honest'), 0);
  assert.equal(L.failures('strange'), 8);
  for (const v of L.bits(4)) assert.equal(L.meet('strange', v), v[0] === v[1]);
  const r = L.routes('strange', [1, 0, 1, 1]);
  assert.equal(L.showPair(r.upper.at(-1)), '(1, (0, (0, 1)))');
  assert.equal(L.showPair(r.lower.at(-1)), '(1, (0, (0, 0)))');
});

test('variance counts arrows', () => {
  const v = Object.fromEntries(Object.entries(L.PRESETS).map(([k, t]) => [k, L.variance(t)]));
  assert.deepEqual(v, { 'Unit ⊕ A': 'co', 'Nat × A × A': 'co', 'Nat → A': 'co', 'A → Nat': 'contra', '(A → Nat) → Nat': 'co', 'A → A': 'both' });
  assert.equal(L.variance(['Option', 'Nat']), 'none');
  assert.equal(L.variance(['→', ['→', ['→', 'A', 'Nat'], 'Nat'], 'Unit']), 'contra');
});

test('derived code', () => {
  const body = t => L.derive(t)?.body;
  assert.equal(body(L.PRESETS['Unit ⊕ A']), 'match e with | .inl x => .inl x | .inr y => .inr (f y)');
  assert.equal(body(['→', 'Nat', 'A']), 'fun x => f (e x)');
  assert.equal(body(['→', 'A', 'Nat']), 'fun x => e (f x)');
  assert.equal(body(['→', ['→', 'A', 'Nat'], 'Nat']), 'fun x => e (fun y => x (f y))');
  assert.equal(body(['→', 'A', 'A']), undefined);
  assert.equal(L.derive(['→', 'A', 'Nat']).name, 'contramap');
  assert.equal(body('Nat'), 'e');
});

test('replacing a part of a type', () => {
  assert.equal(L.showType(L.put(L.PRESETS['A → A'], [1], 'Nat')), 'Nat → A');
  assert.equal(L.showType(L.put('A', [], 'Unit')), 'Unit');
});

test('tests are pulled back always, pushed forward sometimes', () => {
  const all = L.bits(3).map(v => v.map(Boolean));
  for (const f of ctx.window.CatsLogic.functions(3, 3)) {
    for (const p of all) {
      const found = all.filter(q => L.pullTest(f, q).every((x, i) => x === p[i])).length;
      assert.equal(L.pushTest(f, 3, p).count, found);
    }
  }
});

test('the pipeline', () => {
  assert.deepEqual([...L.pipeline('stars', 'isEven', 3).steps], [3, '***', 3, false]);
  assert.equal(L.pipeline('isEmpty', 'id', '').okF, false);
  assert.equal(L.pipeline('id', 'toNat', '').okG, false);
  assert.equal(L.pipeline('spell', 'id', true).kind, 'lmap');
  for (const f in L.PRE) for (const g in L.POST) for (const x of L.VALUES[L.PRE[f].from]) {
    const r = L.pipeline(f, g, x);
    if (r.okF && r.okG) assert.equal(r.steps[3], L.POST[g].run(L.PRE[f].run(x).length));
  }
});
