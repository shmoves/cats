import test from 'node:test';
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import vm from 'node:vm';

const ctx = { window: {}, document: { querySelectorAll: () => [], addEventListener() {} }, console, structuredClone };
vm.createContext(ctx);
for (const f of ['widgets.js', 'widgets/I/9.1.js']) vm.runInContext(readFileSync(new URL(`../../src/${f}`, import.meta.url), 'utf8'), ctx);
const L = ctx.window.CatsLogic9_1, plain = x => JSON.parse(JSON.stringify(x));

test('families and natural families per square', () => {
  assert.deepEqual(Object.values(L.SQUARES).map(s => plain(L.census(s))), [
    { all: 128, natural: 16 }, // 8 choices for people, then Linz is free
    { all: 128, natural: 16 }, // Ana and Ben together: 4 choices, then Bergen and Linz are free
    { all: 64, natural: 8 },   // nothing free
    { all: 128, natural: 16 }, // any teams, three cities forced to Norway, Linz free
    { all: 0, natural: 0 },
  ]);
});

test('the choices left for the second component add up to the natural families', () => {
  for (const s of Object.values(L.SQUARES).filter(q => q.GA.length)) {
    let sum = 0;
    for (const a of ctx.window.CatsLogic.functions(s.FA.length, s.GA.length)) sum += L.fitting({ ...s, a });
    assert.equal(sum, L.census(s).natural);
  }
});

test('which families break, and where', () => {
  const table = Object.fromEntries(Object.keys(L.FAMILIES).map(k => [k, [...new Set(L.failures(k).map(([f]) => f))].join()]));
  assert.deepEqual(table, {
    safeHead: '', reverse: '', twice: '', length: '',
    sort: 'flip,parity,word,size', distinct: 'parity', 'reverse numbers only': 'word,size', 'add 1 to numbers': 'flip,parity,word,size',
  });
  for (const [k, F] of Object.entries(L.FAMILIES)) assert.equal(F.natural, L.failures(k).length === 0);
});

test('a broken square in detail', () => {
  const r = L.run('sort', 'flip', 0);
  assert.deepEqual([r.mapped, r.over, r.top, r.under], ['[6, 8, 7]', '[6, 7, 8]', '[1, 2, 3]', '[8, 7, 6]']);
});

// All functions A^n -> A^m for A = {0, 1, 2} that commute with every A -> A, by brute force.
test('natural families between powers are the wirings', () => {
  const fns = ctx.window.CatsLogic.functions, A = 3;
  for (const [n, m] of [[1, 1], [2, 1], [1, 2], [0, 1], [2, 0]]) {
    const tuples = k => [...fns(k, A)], src = tuples(n), dst = tuples(m), maps = tuples(A), index = t => src.findIndex(u => u.join() === t.join());
    let count = 0;
    for (const h of fns(src.length, dst.length)) count += maps.every(f => src.every((t, i) => dst[h[index(t.map(v => f[v]))]].join() === dst[h[i]].map(v => f[v]).join()));
    assert.equal(count, L.wiring(Array(m).fill(0), n, m).natural, `${n} to ${m}`);
  }
});

test('wiring facts', () => {
  assert.deepEqual(plain(L.wiring([2, 0], 3, 2)), { possible: true, natural: 9, dropped: [1], copied: [], iso: false });
  assert.equal(L.wiring([1, 0], 2, 2).iso, true);
  assert.equal(L.wiring([], 0, 0).iso, true);
  assert.equal(L.boolFunctions(3, 2), 65536);
});
