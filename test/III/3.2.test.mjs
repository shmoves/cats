import test from 'node:test';
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import vm from 'node:vm';

const ctx = vm.createContext({ window: {}, console });
for (const f of ['strings.js', 'widgets/III/3.2.js']) vm.runInContext(readFileSync(new URL('../../src/' + f, import.meta.url), 'utf8'), ctx);
const L = ctx.window.CatsLogicIII3_2, { render } = ctx.window.CatsStrings;
const lists = (base, n) => { let out = [[]], last = [[]]; for (let i = 0; i < n; i++) { last = last.flatMap(l => base.map(b => [...l, b])); out = out.concat(last); } return out; };

test('every picture is legal, and each law keeps its ends', () => {
  for (const l of L.LAWS) {
    for (const s of l.steps) assert.match(render(s.pic), /<svg/);
    const body = s => s.pic.split('\n').filter(x => !x.startsWith('functor')).join('\n');
    render(`functor L : C -> D\nfunctor R : D -> C\n${body(l.steps[1])}\n= x\n${body(l.steps[2])}`);
  }
});
test('every move has an answer in every state', () => {
  for (const l of L.LAWS) for (const s of l.steps) if (!s.done)
    for (const m of Object.keys(L.MOVES)) assert.ok(m === s.move || s.wrong[m], `${l.id} ${m}`);
});
test('the verdicts on the evaluators agree with a search', () => {
  const inner = lists([0, 1, 2, 3, 9], 2), xsss = [...lists(inner, 2), ...lists([[], [0], [1], [4, 2], [9]], 3)];
  for (const e of L.EVALS) {
    assert.equal(e.f([]), e.empty, e.id);
    assert.equal([0, 1, 7, 9, 10, 42].every(x => e.f([x]) === x), e.unit, e.id + ' unit');
    assert.equal(xsss.every(x => { const r = L.routes(e, x); return r.flatEnd === r.innerEnd; }), e.mult, e.id + ' mult');
    if (!e.unit) assert.notEqual(e.f([e.bad1]), e.bad1);
    if (!e.mult) { const r = L.routes(e, e.bad2); assert.notEqual(r.flatEnd, r.innerEnd); }
  }
});
test('all three are adjunctions, with the same monad', () => {
  for (const A of L.ADJ) {
    for (const a of L.ROLLS) { assert.equal(A.R(A.L(a)), L.up(a)); assert.ok(A.objs.includes(A.L(a))); }
    for (const a of L.ROLLS) for (const d of A.objs) assert.equal(A.leq(A.L(a), d), a <= A.R(d), `${A.id} ${a} ${d}`);
  }
});
test('Kleisli is initial and the algebras are terminal; the reverse is false', () => {
  const [K, S, E] = L.ADJ, n = (a, b) => L.functors(a, b).length;
  for (const X of L.ADJ) { assert.equal(n(K, X), 1); assert.equal(n(X, E), 1); }
  assert.equal(n(E, K), 0); assert.equal(n(S, K), 0);
  assert.equal(n(E, S), 1); assert.equal(n(S, S), 216);
});
test('no arrow only where the first condition makes contradictory demands', () => {
  for (const A of L.ADJ) for (const B of L.ADJ) if (!L.functors(A, B).length) assert.ok(L.options(A, B).find(o => !o.left.length).forced.length > 1);
});
test('counts of algebras quoted in the exercises', () => {
  const fns = (n, m) => m ** n;                                 // functions from n elements to m elements
  assert.deepEqual([0, 2, 3].map(n => fns(n + 1, n)), [0, 8, 81]);   // Option
  assert.deepEqual([0, 2].map(n => fns(n * n, n)), [1, 16]);         // pairs
  assert.deepEqual([0, 2].map(n => fns(3 * n, n)), [1, 64]);         // a label out of three
});
