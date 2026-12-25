import test from 'node:test';
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import vm from 'node:vm';

const ctx = { window: {}, document: { querySelectorAll: () => [], addEventListener() {} }, console };
vm.createContext(ctx);
for (const f of ['widgets.js', 'widgets/I/6.2.js']) vm.runInContext(readFileSync(new URL(`../../src/${f}`, import.meta.url), 'utf8'), ctx);
const L = ctx.window.CatsLogic6_2;

test('which refactoring steps are observable', () => {
  const diff = (k, s) => L.differences(L.behave(k, s, 0), L.behave(k, s, 1)).join();
  const table = Object.fromEntries(Object.keys(L.KINDS).map(k => [k, Object.keys(L.STEPS).map(s => diff(k, s)).join(' | ')]));
  assert.deepEqual(table, {
    pure: ' |  |  | ',
    prints: 'output | output | output | output',
    counts: 'result,counter | counter | result | result,counter',
    fails: ' | error,result | error | ',
  });
});

test('results of the counter example', () => {
  const r = (s, side) => L.behave('counts', s, side).result;
  assert.deepEqual([r('inline', 0), r('inline', 1), r('swap', 0), r('swap', 1), r('macro', 0), r('macro', 1)], [22, 23, 11, 9, 121, 132]);
});

// A model of the terms: options are {some: v} or null, and x, f, g are chosen so that nothing is equal by accident.
const value = t => {
  if (t === 'none') return null;
  if (t === 'x') return 'x';
  if (t[0] === 'some') return { some: value(t[1]) };
  return func(t[1])(value(t[2]));
};
const func = t => {
  if (t === 'id') return v => v;
  if (t === 'f' || t === 'g') return v => `${t}(${JSON.stringify(v)})`;
  if (t[0] === 'comp') return v => func(t[1])(func(t[2])(v));
  return m => (m === null ? null : { some: func(t[1])(m.some) });
};

test('every rewriting move keeps the meaning, to depth 3', () => {
  let n = 0;
  for (const G of L.GOALS) for (const start of [G.l, G.r]) {
    assert.deepEqual(value(G.l), value(G.r));
    let layer = [start];
    for (let d = 0; d < 3; d++) {
      layer = layer.flatMap(t => L.EQUATIONS.flatMap(e => [false, true].flatMap(b => L.moves(t, e, b).map(m => m.whole))));
      for (const t of layer) { n++; assert.deepEqual(value(t), value(start), L.show(t)); assert.ok(L.size(t) <= 13); }
    }
  }
  assert.ok(n > 100);
});

test('inlining alone finishes every goal, and terms print as on the page', () => {
  const normal = t => { for (const e of L.EQUATIONS) { const m = L.moves(t, e, false)[0]; if (m) return normal(m.whole); } return L.show(t); };
  assert.equal(L.GOALS.map(g => `${normal(g.l)}/${normal(g.r)}`).join(' '), 'none/none some x/some x none/none some (g (f x))/some (g (f x))');
  assert.equal(L.show(L.GOALS[3].l), 'map (g ∘ f) (some x)');
  assert.equal(L.show(L.GOALS[3].r), '(map g ∘ map f) (some x)');
});

test('map f none = none cannot be used backwards without choosing f', () => {
  assert.ok(L.undetermined(L.EQUATIONS[0], true));
  assert.equal(L.EQUATIONS.filter(e => L.undetermined(e, true)).length, 1);
});

test('the four combinations of laws', () => {
  const holds = n => ['idOk', 'compOk'].map(l => L.counterexample(n, l) === null).join();
  assert.deepEqual(Object.fromEntries(Object.keys(L.CANDIDATES).map(n => [n, holds(n)])), {
    'Apply to each': 'true,true', 'Reverse as well': 'false,false', 'Forget everything': 'false,true',
    'Drop the first': 'false,false', 'Write each twice': 'false,false', 'Look at the types': 'true,false',
  });
  assert.equal(new Set([...L.lists(3, 3)].map(String)).size, 40);
});

test('mapping is free, memory saves calls, values never change', () => {
  const s = L.makeLazy();
  s.map('+ 1'); s.map('× 2');
  assert.equal(s.calls, 0);
  assert.equal(s.ask(3), 20); assert.equal(s.calls, 3);
  s.ask(3); assert.equal(s.calls, 6);
  s.setRemember(true); s.ask(3); s.ask(3); assert.equal(s.calls, 9);
  s.map('+ 1'); assert.equal(s.ask(3), 21); assert.equal(s.calls, 10);
  assert.equal(s.formula(), '(((n × n) + 1) × 2) + 1');
});
