import test from 'node:test';
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import vm from 'node:vm';

const ctx = vm.createContext({ window: {}, console });
for (const f of ['strings.js', 'widgets/III/4.1.js']) vm.runInContext(readFileSync(new URL('../../src/' + f, import.meta.url), 'utf8'), ctx);
const L = ctx.window.CatsLogicIII4_1, { render } = ctx.window.CatsStrings;
const plain = x => JSON.parse(JSON.stringify(x));
const words = n => { let out = [[]], last = [[]]; for (let i = 0; i < n; i++) { last = last.flatMap(w => ['L', 'O'].map(f => [...w, f])); out = out.concat(last); } return out; };
const every = f => { for (const l of words(L.MAX)) for (const r of words(L.MAX)) for (const d of Object.keys(L.DOTS)) f(l, d, r); };

test('every picture that can be built is legal', () => every((l, d, r) => assert.match(render(L.picture(l, d, r)), /<svg/)));
test('all strings are read once, and the end is the component', () => every((l, d, r) => {
  assert.equal(L.order(l, r).length, l.length + r.length);
  assert.deepEqual(plain(L.read(l, r, l.length + r.length)), { place: r, lifts: l });
  assert.deepEqual(plain(L.read(l, r, 0)), { place: [], lifts: [] });
}));
test('known components', () => {
  const at = (l, d, r) => L.read(l, r, 9);
  assert.equal(L.formula('hd', at(['L'], 'hd', ['O'])), 'L(hd<sub>O a</sub>)');
  assert.equal(L.code('hd', at(['L'], 'hd', ['O'])), 'List.map (first.app (Option Nat))');
  assert.equal(L.code('fl', at(['O', 'L'], 'fl', [])), 'Option.map (List.map (listM.μ.app Nat))');
  assert.equal(L.type(['O', 'L', 'L']), 'Option (List (List Nat))');
});
test('values: lifting works on every inner list, shifting on the outer one', () => {
  const v = [[1, 2], [], [3]];
  assert.equal(L.show(['O', 'L'], L.run([], 'hd', v).value), 'some [1, 2]');
  assert.deepEqual(plain(L.run(['L'], 'hd', v)), { value: [{ some: 1 }, null, { some: 3 }], runs: 3 });
  assert.equal(L.show(['L', 'O'], L.run(['L'], 'hd', v).value), '[some 1, none, some 3]');
  assert.deepEqual(plain(L.run([], 'fl', [[[1], [2]], [[3]]]).value), [[1], [2], [3]]);
  assert.deepEqual(plain(L.run(['L'], 'fl', [[[1], [2]], [[3]]]).value), [[1, 2], [3]]);
});
test('samples have the right shape, and results can be shown', () => every((l, d, r) => {
  const { from, to } = L.strips(l, d, r), v = L.sample(from), out = L.run(l, d, v);
  assert.doesNotMatch(L.show(from, v) + L.show(to, out.value), /undefined|NaN|object/);
  assert.ok(L.show(from, v).length < 260, L.show(from, v)); assert.ok(out.runs > 0);
}));

// The three languages, evaluated on lists with sum and product. The pictures are run dot by dot.
const sum = xs => xs.reduce((a, b) => a + b, 0), product = xs => xs.reduce((a, b) => a * b, 1), pow = n => 2 ** n;
const arrows = { η: x => [x], μ: x => x.flat(), σ: sum, λ: product, f: pow };
const meaning = (text, v) => {
  for (const line of text.split('\n').slice(1)) {
    const depth = line.slice(0, line.indexOf('[')).split(/\s+/).filter(Boolean).length, name = line.match(/\[(\S):/)[1];
    const go = (k, x) => (k ? x.map(y => go(k - 1, y)) : arrows[name](x));
    v = go(depth, v);
  }
  return v;
};
const programs = {
  unit: [x => sum([x]), x => x], mult: [x => sum(x.flat()), x => sum(x.map(sum))], assoc: [x => x.flat().flat(), x => x.map(y => y.flat()).flat()],
  whole: [x => [x].flat(), x => x], inside: [x => x.map(y => [y]).flat(), x => x], hom: [x => pow(sum(x)), x => product(x.map(pow))],
  etanat: [x => [x].map(sum), x => [sum(x)]], munat: [x => x.flat().map(sum), x => x.map(y => y.map(sum)).flat()],
};
const start = { unit: 42, mult: [[5, 3], [], [1]], assoc: [[[1], [2]], [[3]], []], whole: [1, 2], inside: [1, 2], hom: [2, 3], etanat: [1, 2], munat: [[[1, 2], [3]], [[4]]] };
test('picture and program agree side by side, on a value', () => {
  for (const s of L.STATEMENTS) {
    assert.match(render(s.pic), /<svg/);
    const sides = s.pic.split('\n').filter(l => !l.startsWith('functor')).join('\n').split('\n= x\n');
    sides.forEach((p, k) => assert.deepEqual(plain(meaning(p, start[s.id])), plain(programs[s.id][k](start[s.id])), s.id + k));
    assert.deepEqual(programs[s.id][0](start[s.id]), programs[s.id][1](start[s.id]));
  }
});
test('three different choices for every statement', () => {
  for (const s of L.STATEMENTS) { const c = L.choices(s.id); assert.equal(new Set(c).size, 3); assert.ok(c.includes(s.id)); assert.ok(c.every(x => L.STATEMENTS.some(q => q.id === x))); }
});
test('sixteen evaluators: 2 with both laws, 2 and 2 with one, 10 with none', () => {
  const n = [0, 0, 0, 0]; for (const t of L.ALL) { n[L.kind(t)]++; assert.ok(L.story(t).length > 20); }
  assert.deepEqual(n, [10, 2, 2, 2]);
  assert.equal(L.kind([true, false, false, true]), 3); assert.equal(L.kind([true, false, true, true]), 1); assert.equal(L.kind([false, false, false, false]), 2);
});
