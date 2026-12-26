import test from 'node:test';
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import vm from 'node:vm';

const ctx = { window: {}, console };
vm.runInNewContext(readFileSync(new URL('../../src/widgets/II/8.1.js', import.meta.url), 'utf8'), ctx);
const L = ctx.window.CatsLogicII8_1;
const plain = x => JSON.parse(JSON.stringify(x));
const ev = (alg, i) => L.evaluate(L.ALGEBRAS[alg].act, L.EXPRS[i].e);

test('the algebras evaluate the sample expressions', () => {
  assert.deepEqual([0, 1, 2, 3].map(i => ev('value', i)), [20, 14, 90, 60]);
  assert.deepEqual([0, 1, 2, 3].map(i => ev('depth', i)), [3, 3, 3, 4]);
  assert.equal(ev('text', 0), '((2 + 3) × 4)');
  for (let i = 0; i < 4; i++) {
    assert.equal(ev('digit', i), ev('value', i) % 10);
    assert.equal(ev('zero', i), ev('value', i) === 0);
  }
});

test('evaluating ready layers until none is left reaches every layer once', () => {
  for (const { e } of L.EXPRS) {
    const done = new Set(), all = L.paths(e);
    for (;;) {
      const p = all.find(q => L.ready(e, done, q));
      if (p === undefined) break;
      done.add(p);
    }
    assert.equal(done.size, all.length);
  }
});

test('which squares commute, checked beyond the numbers of the widget', () => {
  const ok = L.SQUARES.map(S => L.failures(S, 40).length === 0);
  assert.deepEqual(plain(ok), [true, true, true, false, false, false]);
  const kinds = L.SQUARES.map(S => [...new Set(L.failures(S).map(l => l[0]))].join());
  assert.deepEqual(plain(kinds), ['', '', '', 'num,mul', 'num,add', 'num']);
});

test('the listed finite fixed points are right', () => {
  for (const F of L.FUNCTORS) for (let x = 0n; x < 60n; x++) assert.equal(F.f(x) === x, F.fixed(x), `${F.name} at ${x}`);
});

test('chains', () => {
  const from = (id, s) => L.chain(L.FUNCTORS.find(F => F.id === id), s);
  assert.deepEqual(from('power', 0).xs.slice(0, 6).map(String).join(), '0,1,2,4,16,65536');
  assert.equal(from('power', 0).settled, false);
  assert.equal(from('double', 0).settled, true);
  assert.equal(from('double', 1).settled, false);
  assert.equal(from('const', 2).settled, true);
  assert.equal(from('list', 0).xs.join(), '0,1,3,7,15,31,63');
});

test('closed sets of the graph', () => {
  assert.deepEqual(plain(L.subsets.filter(L.closed)), [[1, 2, 3], [1, 2, 3, 4, 5], [1, 2, 3, 4, 5, 6]]);
  assert.deepEqual(plain(L.subsets.filter(L.fixed)), [[1, 2, 3], [1, 2, 3, 4, 5]]);
});
