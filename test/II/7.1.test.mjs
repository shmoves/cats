import test from 'node:test';
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import vm from 'node:vm';

const ctx = { window: {}, document: { querySelectorAll: () => [], addEventListener() {} }, console, structuredClone };
vm.createContext(ctx);
for (const f of ['widgets.js', 'widgets/II/7.1.js']) vm.runInContext(readFileSync(new URL(`../../src/${f}`, import.meta.url), 'utf8'), ctx);
const L = ctx.window.CatsLogicII7_1, plain = x => JSON.parse(JSON.stringify(x));
const first = (s, n) => Array.from({ length: n }, (_, k) => s(k));

test('the co-fish by hand', () => {
  const env = L.COMONADS.Environment.value('VAT 20 %, free from 50 €');
  assert.equal(L.cofish('Environment', env, 'gross', 'withPostage'), 53);
  assert.equal(L.cofish('Environment', env, 'withPostage', 'gross'), 54);
  // sums 8, 15, then their change
  assert.equal(L.cofish('Stream', L.STREAMS.measured.at, 'sum2', 'change'), 7);
  // [9,0,0,0,0]: neighbours give [0,9,0,0,9], and once more 9 + 9
  assert.deepEqual(plain(L.refill('Ring', [9, 0, 0, 0, 0], 'neighbours')), [0, 9, 0, 0, 9]);
  assert.equal(L.cofish('Ring', [9, 0, 0, 0, 0], 'neighbours', 'neighbours'), 18);
});

test('extract is neutral for the co-fish, and refilling is associative', () => {
  for (const [kind, C] of Object.entries(L.COMONADS)) for (const i of C.inputs) {
    const w = C.value(i), names = Object.keys(C.funs), ends = u => names.map(n => C.funs[n].run(u));
    for (const f of names) {
      assert.equal(L.cofish(kind, w, f, 'extract'), C.funs[f].run(w));
      assert.equal(L.cofish(kind, w, 'extract', f), C.funs[f].run(w));
      // every place of the refilled value holds what f says about the view from that place
      for (const [n, v] of C.views(w).entries()) assert.equal(C.funs.extract.run(C.views(L.refill(kind, w, f))[n]), C.funs[f].run(v));
      for (const g of names) {
        const two = L.refill(kind, L.refill(kind, w, f), g);
        C.views(two).forEach((v, n) => assert.equal(C.funs.extract.run(v), L.cofish(kind, C.views(w)[n], f, g)));
        assert.equal(ends(two).length, names.length);
      }
    }
  }
});

test('moving average by hand', () => {
  assert.deepEqual(first(L.extend('avg3', L.STREAMS.measured.at), 5), [6, 7, 6, 4, 5]);
  assert.deepEqual(first(L.extend('change', L.STREAMS.squares.at), 5), [1, 3, 5, 7, 9]);
});

test('the formulas for two passes', () => {
  const T = {
    avg2: s => (s(0) + 2 * s(1) + s(2)) / 4, avg3: s => (s(0) + 2 * s(1) + 3 * s(2) + 2 * s(3) + s(4)) / 9, change: s => s(2) - 2 * s(1) + s(0),
    max3: s => Math.max(s(0), s(1), s(2), s(3), s(4)), next: s => s(2), tenfold: s => 100 * s(0),
  };
  assert.deepEqual(Object.keys(T).sort(), Object.keys(L.FILTERS).sort());
  for (const f of Object.keys(T)) for (const { at } of Object.values(L.STREAMS)) {
    const twice = L.extend(f, L.extend(f, at));
    for (let n = 0; n < 12; n++) assert.ok(Math.abs(twice(n) - T[f](k => at(n + k))) < 1e-9, f);
  }
});

test('the spike reaches as many entries as the filter is wide', () => {
  for (const f of ['avg2', 'avg3', 'change', 'max3']) {
    const hit = first(L.extend(f, L.STREAMS.spike.at), 12).map((v, n) => [v, n]).filter(p => p[0]).map(p => p[1]);
    assert.equal(hit.length, L.FILTERS[f].width);
    assert.ok(hit.every(n => n <= 5));
  }
});

test('the rules on the ring', () => {
  const say = { 90: (l, c, r) => l !== r, 232: (l, c, r) => l + c + r > 1, 30: (l, c, r) => l !== (c | r), 170: (l, c, r) => r, 204: (l, c) => c };
  for (const [k, f] of Object.entries(say)) for (const l of [0, 1]) for (const c of [0, 1]) for (const r of [0, 1]) assert.equal(L.answer(+k, l, c, r), +!!f(l, c, r));
  assert.deepEqual(plain(L.stepRing(90, [0, 0, 0, 1, 0, 0, 0, 0])), [0, 0, 1, 0, 1, 0, 0, 0]);
  assert.deepEqual(plain(L.stepRing(204, [1, 0, 1, 1])), [1, 0, 1, 1]);
  assert.deepEqual(plain(L.stepRing(170, [1, 0, 0, 1])), [0, 0, 1, 1]);
  // two steps of rule 90 look two cells away
  const w = [1, 0, 1, 1, 0, 0, 1, 0, 0, 0];
  assert.deepEqual(plain(L.stepRing(90, L.stepRing(90, w))), w.map((_, i) => w[(i + 8) % 10] ^ w[(i + 2) % 10]));
});

test('which law each candidate breaks', () => {
  const ok = Object.fromEntries(Object.keys(L.DUPS).map(d => [d, plain(L.laws(d).ok)]));
  assert.deepEqual(ok, { turn: [true, true, true], clamp: [true, true, true], copy: [true, false, true], stuck: [false, true, true], nosy: [true, true, false], back: [true, false, false] });
  assert.deepEqual(plain(L.dup('turn', L.W3)), [['a', 'b', 'c'], ['b', 'c', 'a'], ['c', 'a', 'b']]);
});

test('on two places there are four comonads with this functor', () => {
  let n = 0;
  for (const e of [0, 1]) for (let t = 0; t < 16; t++) {
    const op = (x, y) => (t >> (2 * x + y)) & 1, P = [0, 1];
    if (P.every(x => op(e, x) === x && op(x, e) === x) && P.every(x => P.every(y => P.every(z => op(op(x, y), z) === op(x, op(y, z)))))) n++;
  }
  assert.equal(n, 4);
});
