import test from 'node:test';
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import vm from 'node:vm';

const ctx = { window: {}, document: { querySelectorAll: () => [], addEventListener() {} }, console, structuredClone };
vm.createContext(ctx);
for (const f of ['widgets.js', 'widgets/II/9.1.js']) vm.runInContext(readFileSync(new URL(`../../src/${f}`, import.meta.url), 'utf8'), ctx);
const L = ctx.window.CatsLogic9_1, plain = x => JSON.parse(JSON.stringify(x));
const range = n => Array.from({ length: n }, (_, i) => i);

test('updating a path rebuilds the path and shares the rest', () => {
  const p = 'address.street.number', n = L.set(L.ADA, p, 8);
  assert.equal(L.get(n, p), 8);
  assert.equal(L.get(L.ADA, p), 7);
  assert.equal(L.get(n, 'address.city'), 'Graz');
  assert.notEqual(n.fields.address, L.ADA.fields.address);
  assert.deepEqual(plain(L.shared(p)), ['name', 'address.street.name', 'address.city']);
  assert.deepEqual(plain(L.shared('name')), ['address', 'address.street', 'address.street.name', 'address.street.number', 'address.city']);
  assert.equal(L.byLens(p), 'addressL ⋙ streetL ⋙ numberL');
  assert.match(L.byHand(p), /name := p\.name[\s\S]*name := p\.address\.street\.name[\s\S]*number := new[\s\S]*city := p\.address\.city/);
  for (const q of L.paths(L.ADA).filter(Boolean)) for (const v of L.NEW[q]) {
    assert.equal(L.show(L.get(L.set(L.ADA, q, v), q)), L.show(v));
    assert.notEqual(L.show(L.get(L.ADA, q)), L.show(v));
  }
});

test('each wrong setter breaks exactly one law', () => {
  const broken = Object.fromEntries(Object.entries(L.SETS).map(([k, s]) => [k, Object.entries(L.laws(s)).filter(([, l]) => l.bad.length).map(([n]) => n)]));
  assert.deepEqual(plain(broken), {
    'Keeps the brightness': [], 'Starts again at 1': ['getPut'], 'Does nothing': ['putGet'],
    'Brighter at each change': ['putPut'], 'Bright turns into dim': [],
  });
  assert.deepEqual(plain(L.laws(L.SETS['Does nothing'])).putPut.total, 24);
  assert.deepEqual(plain(L.rests(L.SETS['Bright turns into dim'])), [[0, 5], [1, 4], [2, 3]]);
});

test('lawful setters are counted by matchings', () => {
  const cases = [[[0, 1], 2], [[0, 0, 1, 1], 2], [[0, 1, 1, 1], 2], [[0, 1, 1], 2], [[0, 1, 2], 3], [[0, 0, 0], 1], [[0, 0, 0], 2], [[0, 0, 1], 2]];
  for (const [f, k] of cases) assert.equal(L.lensCount(f, k), L.bruteLenses(f, k), `${f} ${k}`);
  assert.equal(L.lensCount([0, 0, 1, 1], 2), 2);
  assert.deepEqual(Object.values(L.PARTS).map(p => L.lensCount(p.f, p.k)), [6, 4, 0, 6, 1]);
});

test('every grid is a lawful lens, and all grids differ', () => {
  for (const { f, k } of Object.values(L.PARTS)) {
    const seen = new Set();
    for (const i of range(L.lensCount(f, k))) {
      const g = L.grid(f, k, i), set = (s, a) => L.gridSet(g, s, a);
      for (const s of range(6)) {
        assert.equal(set(s, f[s]), s);
        for (const a of range(k)) { assert.equal(f[set(s, a)], a); for (const b of range(k)) assert.equal(set(set(s, a), b), set(s, b)); }
      }
      seen.add(JSON.stringify(range(6).map(s => range(k).map(a => set(s, a)))));
    }
    assert.equal(seen.size, L.lensCount(f, k));
  }
});

test('choosing the functor', () => {
  const p = 'address.street.number';
  assert.equal(L.walk('const', 'id', 7).result, 7);
  assert.equal(L.get(L.walk('id', 'always 8', 7).result, p), 8);
  assert.equal(L.walk('option', '− 10, if possible', 7).result.length, 0);
  assert.equal(L.get(L.walk('option', '− 10, if possible', 12).result[0], p), 2);
  assert.deepEqual(plain(L.walk('list', 'both neighbours', 7).result.map(q => L.get(q, p))), [5, 9]);
  assert.equal(L.walk('log', '+ 2, and say so', 7).result[1], 'was 7');
  assert.equal(L.walk('option', 'some (n + 2)', 7).up[0].type, 'Option Person');
});

test('numbers of reads and writes quoted in the exercise', () => {
  for (const n of range(8).map(i => i + 1)) {
    assert.deepEqual(plain(L.cost(n, false, 'set')), { reads: n - 1, writes: n });
    assert.deepEqual(plain(L.cost(n, true, 'set')), { reads: n * (n - 1) / 2, writes: n });
    assert.deepEqual(plain(L.cost(n, false, 'over')), { reads: 2 * n - 1, writes: n });
    assert.deepEqual(plain(L.cost(n, true, 'over')), { reads: n * (n + 1) / 2, writes: n });
    assert.deepEqual(plain(L.cost(n, true, 'vl')), { reads: n, writes: n });
  }
});
