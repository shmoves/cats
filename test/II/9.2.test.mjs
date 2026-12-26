import test from 'node:test';
import assert from 'node:assert/strict';
import { readFileSync, existsSync } from 'node:fs';
import vm from 'node:vm';

const ctx = { window: {}, document: { querySelectorAll: () => [], addEventListener() {} }, console, structuredClone };
vm.createContext(ctx);
for (const f of ['widgets.js', 'widgets/II/9.2.js']) vm.runInContext(readFileSync(new URL(`../../src/${f}`, import.meta.url), 'utf8'), ctx);
const L = ctx.window.CatsLogicII9_2, plain = x => JSON.parse(JSON.stringify(x));

test('which setter breaks which law', () => {
  const got = Object.fromEntries(L.PRESETS.map(p => { const f = L.failures(p.set); return [p.id, ['getPut', 'putGet', 'putPut'].filter(k => f[k].length)]; }));
  assert.deepEqual(plain(got), { keep: [], one: ['getPut'], none: ['putGet'], more: ['putPut'], turn: [] });
});

test('law 1 is GetPut and law 2 is PutGet with PutPut, at every lamp, for 5000 random setters', () => {
  let seed = 7; const rnd = n => (seed = (seed * 1103515245 + 12345) % 2147483648) % 9973 % n;
  const sets = [...L.PRESETS.map(p => plain(p.set)), ...Array.from({ length: 5000 }, () => L.LAMPS.map(() => [rnd(6), rnd(6)]))];
  for (const set of sets) {
    const f = plain(L.failures(set));
    assert.deepEqual(f.law1, f.getPut);
    assert.deepEqual(f.law2, [...new Set([...f.putGet, ...f.putPut])].sort());
    for (const s of L.LAMPS) {
      const r = L.follow(set, s);
      assert.ok(r.outer);
      assert.equal(r.cells.some(c => !c.position), f.putGet.includes(s));
      assert.equal(r.cells.some(c => c.entries.includes(false)), f.putPut.includes(s));
    }
  }
});

test('the example computed in the text: brighter at each change, red 1', () => {
  const { set } = L.PRESETS.find(p => p.id === 'more'), r = L.follow(set, 0);
  assert.deepEqual(plain(r.w), { u: [0, 4], p: 0 });
  assert.deepEqual(plain(r.one.u[1]), { u: [0, 4], p: 1 });
  assert.deepEqual(plain(r.two.u[1]), { u: [2, 4], p: 1 });
  assert.ok(r.law1 && !r.law2);
  assert.deepEqual(plain(r.two.u[0]), plain(r.one.u[0]));
});

test('how many coalgebras fit', () => {
  assert.deepEqual(plain(L.count(2)), { all: 64, fit: 2 });
  assert.deepEqual(plain(L.count(3)), { all: 5832, fit: 0 });
  assert.deepEqual(plain(L.count(4)), { all: 1048576, fit: 12 });
});

test('the five forms agree', () => {
  for (const l of L.LENSES) for (const i of [0, 1]) for (const F of L.FUNCTORS) {
    const c = L.chain(l.id, i, F.id);
    assert.deepEqual(plain(c.lifted), plain(c.viaTheta));
    assert.deepEqual(plain(c.withU), plain(F.map(l.u)(c.lifted)));
    if (F.id === 'const') assert.deepEqual(plain(c.lifted), plain(l.get(l.wholes[i])));
  }
  assert.equal(L.FUNCTORS[2].show(L.chain('first', 0, 'list').lifted), '[(2, 8), (4, 8)]');
  assert.equal(L.FUNCTORS[2].show(L.chain('first', 0, 'list').withU), '[10, 12]');
});

test('the map: every link exists, every node has a connection', () => {
  for (const n of L.NODES) {
    assert.ok(L.edgesOf(n.id).length > 0, n.id);
    if (!n.link.startsWith('..')) assert.ok(existsSync(new URL(`../../content/II/${n.link.replace('.html', '.md')}`, import.meta.url)), n.link);
  }
  for (const [a, b] of L.EDGES) assert.ok(L.NODES.some(n => n.id === a) && L.NODES.some(n => n.id === b));
});
