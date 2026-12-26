import test from 'node:test';
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import vm from 'node:vm';

const ctx = { window: {}, document: { querySelectorAll: () => [], addEventListener() {} }, console, structuredClone };
vm.createContext(ctx);
for (const f of ['widgets.js', 'widgets/II/8.2.js']) vm.runInContext(readFileSync(new URL(`../../src/${f}`, import.meta.url), 'utf8'), ctx);
const L = ctx.window.CatsLogic8_2, plain = x => JSON.parse(JSON.stringify(x));
const run = (fam, alg, t) => plain(L.evaluate(L.FAMILIES[fam].algebras[alg].f, t));

test('catamorphisms by hand', () => {
  const e = L.FAMILIES.Expressions.values;
  assert.equal(run('Expressions', 'value', e['(2 + 3) · 4']), 20);
  assert.equal(run('Expressions', 'value', e['2 + (3 · 4)']), 14);
  assert.equal(run('Expressions', 'depth', e['(2 + 3) · 4']), 3);
  assert.equal(run('Expressions', 'text', e['(2 + 3) · 4']), '((2 + 3) * 4)');
  assert.equal(run('Lists', 'binary, ones first', L.lst([1, 0, 1])), 5);
  assert.equal(run('Lists', 'binary, ones first', L.lst([0, 1])), 2);
  const fib = [0, 1, 1, 2, 3, 5, 8, 13];
  for (let n = 0; n < 7; n++) {
    assert.deepEqual(run('Numbers', 'Fibonacci pair', L.nat(n)), { p: [fib[n], fib[n + 1]] });
    assert.equal(run('Numbers', 'power of 2', L.nat(n)), 2 ** n);
    assert.equal(run('Numbers', 'even?', L.nat(n)), n % 2 === 0);
  }
});

test('list algebras agree with the library functions', () => {
  for (const es of [[], [3], [5, 1, 4], [2, 2, 1, 9, 0]]) {
    assert.equal(run('Lists', 'sum', L.lst(es)), es.reduce((a, b) => a + b, 0));
    assert.equal(run('Lists', 'length', L.lst(es)), es.length);
    assert.deepEqual(run('Lists', 'insert', L.lst(es)), [...es].sort((a, b) => a - b));
  }
});

test('labels are the parts they stand for', () => {
  for (const F of Object.values(L.FAMILIES)) for (const [name, t] of Object.entries(F.values)) assert.equal(t.src, name);
});

test('every layer is opened once and combined once, parts before the whole', () => {
  for (const F of Object.values(L.FAMILIES)) for (const t of Object.values(F.values)) for (const mode of ['nested', 'phases']) {
    const evs = L.events(t, mode), key = e => e.path.join('.');
    assert.equal(evs.length, 2 * L.size(t));
    const opened = new Set(), done = new Set();
    for (const e of evs) {
      if (e.type === 'open') { assert.ok(!e.path.length || opened.has(e.path.slice(0, -1).join('.'))); opened.add(key(e)); }
      else { L.at(t, e.path).kids.forEach((_, i) => assert.ok(done.has([...e.path, i].join('.')))); done.add(key(e)); }
    }
    assert.equal(done.size, L.size(t));
  }
});

test('the term rewrites from cata t to the value', () => {
  const t = L.FAMILIES.Expressions.values['(2 + 3) · 4'], f = L.FAMILIES.Expressions.algebras.value.f, evs = L.events(t);
  const term = k => L.term(t, f, L.states(t, evs, k));
  assert.equal(term(0), 'cata ((2 + 3) · 4)');
  assert.equal(term(1), 'alg (mul (cata (2 + 3)) (cata (4)))');
  assert.equal(term(7), 'alg (mul 5 (cata (4)))');
  assert.equal(term(evs.length), '20');
});

test('machines', () => {
  const outs = (n, s, k = 40) => { const r = L.machine(n, s, k); return [r.end, plain(r.rows.filter(x => x.out !== null).map(x => x.out))]; };
  assert.deepEqual(outs('squares', 0, 5), ['open', [0, 1, 4, 9, 16]]);
  assert.deepEqual(outs('countdown', 3), ['nil', [3, 2, 1]]);
  assert.deepEqual(outs('binary digits', 6), ['nil', [0, 1, 1]]);
  assert.deepEqual(outs('decimals', [1, 4]), ['nil', [2, 5]]);
  assert.deepEqual(outs('decimals', [3, 8]), ['nil', [3, 7, 5]]);
  assert.deepEqual(outs('decimals', [1, 3]), ['again', [3]]);
  assert.deepEqual(outs('decimals', [1, 7]), ['again', [1, 4, 2, 8, 5, 7]]);
  assert.deepEqual(outs('sieve', L.range(2, 30)), ['nil', [2, 3, 5, 7, 11, 13, 17, 19, 23, 29]]);
});

test('reading undoes writing: binary digits, then the binary algebra', () => {
  for (let n = 0; n < 40; n++) assert.equal(run('Lists', 'binary, ones first', L.lst(plain(L.machine('binary digits', n, 99).rows.filter(x => x.out !== null).map(x => x.out)))), n);
});

test('least and greatest fixed points, against all subsets', () => {
  for (const g of Object.values(L.GRAPHS)) for (const stop of [true, false]) {
    const f = L.onward(g, stop), { up, down } = L.fixpoints(g, stop), least = up.at(-1), most = down.at(-1);
    let seen = 0;
    for (let m = 0; m < 2 ** g.n; m++) {
      const S = L.range(0, g.n - 1).filter(i => m >> i & 1);
      if (f(S).join() !== S.join()) continue;
      seen++;
      assert.ok(least.every(i => S.includes(i)) && S.every(i => most.includes(i)));
    }
    assert.ok(seen >= 1);
    assert.equal(f(least).join(), least.join());
    assert.equal(f(most).join(), most.join());
    if (!stop) assert.equal(least.length, 0);
  }
  const { up, down } = L.fixpoints(L.GRAPHS['A loop with a way out'], true);
  assert.deepEqual(plain([up.at(-1), down.at(-1)]), [[0, 1, 3], [0, 1, 2, 3]]);
});

test('sorting: both orders use the same tree, and the mistake never ends', () => {
  for (const s of ['quicksort', 'merge sort']) for (const xs of [[], [3], [3, 1, 4, 2], [4, 2, 6, 1, 3, 5], [2, 2, 1]]) {
    const t = L.grow(s, xs);
    assert.ok(!t.cut);
    assert.deepEqual(plain(L.evaluate(L.SORTS[s].f, t)), [...xs].sort((a, b) => a - b));
    assert.equal(L.peak(L.events(t, 'phases')), L.size(t));
    assert.ok(L.peak(L.events(t)) <= L.size(t));
  }
  assert.ok(L.grow('merge sort with a mistake', [3, 1, 4, 2]).cut);
  assert.ok(L.events(L.grow('merge sort with a mistake', [3, 1])).every(e => e.type === 'open'));
  assert.ok(!L.grow('merge sort with a mistake', []).cut);
});
