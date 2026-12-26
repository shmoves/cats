import test from 'node:test';
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import vm from 'node:vm';

const ctx = { window: {}, document: { querySelectorAll: () => [], addEventListener() {} }, console, structuredClone };
vm.createContext(ctx);
for (const f of ['widgets.js', 'widgets/III/7.2.js']) vm.runInContext(readFileSync(new URL(`../../src/${f}`, import.meta.url), 'utf8'), ctx);
const L = ctx.window.CatsLogic7_2, plain = x => JSON.parse(JSON.stringify(x));
const count = (road, on) => { const T = L.trips(road, on); return [T.sum.length, T.gluings.length, T.classes.length, T.end.length]; };

test('round trips: sum, gluings, coend, end', () => {
  assert.deepEqual(count('one', ['red', 'blue']), [4, 2, 2, 2]);
  assert.deepEqual(count('one', ['red', 'blue', 'white', 'grey']), [6, 2, 4, 2]);
  assert.deepEqual(count('one', ['white', 'grey']), [2, 0, 2, 0]);
  assert.deepEqual(count('none', ['white', 'grey']), [2, 0, 2, 1]);
  assert.deepEqual(count('both', ['red', 'blue', 'green']), [6, 6, 3, 3]);
  assert.deepEqual(count('one', []), [0, 0, 0, 0]);
  assert.deepEqual(plain(L.trips('one', ['red', 'blue']).classes), [['Ash: road + red', 'Birch: red + road'], ['Ash: road + blue', 'Birch: blue + road']]);
});

test('functions on Bool: three classes, told apart by fixed points', () => {
  assert.deepEqual(plain(L.sceneClasses('functions')), [['id'], ['not'], ['to false', 'to true']]);
  assert.equal(L.clashes('functions', [2, 0, 1, 1]).length, 0);
  assert.ok(L.clashes('functions', [1, 0, 0, 1]).length > 0);
  assert.equal(L.clashes('functions', [2, 2, 1, 1]).length, 0);
  // every gluing r∘f ~ f∘r is a consequence of those that are listed
  const cls = L.sceneClasses('functions'), of = x => cls.findIndex(c => c.includes(x));
  for (const f of L.SCENES.functions.entries) for (const r of L.SCENES.functions.entries) assert.equal(of(L.after(r, f)), of(L.after(f, r)));
});

test('handlers that fit are functions on the coend', () => {
  for (const s of ['ferries', 'functions']) for (const n of [2, 3]) assert.equal(L.fitting(s, n).length, n ** L.sceneClasses(s).length);
  assert.equal(L.handlers(4, 2).length, 16);
  assert.equal(L.fitting('ferries', 2).length, 4);
  assert.equal(L.clashes('ferries', L.SCENES.ferries.presets['which ferry?']).length, 0);
  assert.equal(L.clashes('ferries', L.SCENES.ferries.presets['which town?']).length, 2);
});

test('the calculation explains every wrong choice', () => {
  L.CALC.slice(0, -1).forEach(c => assert.deepEqual(Object.keys(c.wrong).concat(c.rule).sort(), Object.keys(L.RULES).sort()));
});

test('every move on words is a gluing and keeps the list; the normal form is one gluing away', () => {
  const key = s => JSON.stringify(s), seen = new Set(), todo = Object.values(plain(L.STARTS));
  while (todo.length && seen.size < 4000) {
    const s = todo.pop();
    if (seen.has(key(s))) continue;
    seen.add(key(s));
    assert.ok(s.word.every(i => i >= 0 && i < s.values.length));
    const near = L.normal(s), [n0, n1] = L.forward(near.word, s.word, s.values);
    assert.deepEqual([plain(n0), plain(n1)], [plain(near), plain(s)]);
    assert.ok(L.isNormal(near));
    const ms = L.moves(s);
    assert.ok(ms.length || L.isNormal(s) || s.word.length);
    for (const m of ms) {
      const [from, to] = m.dir > 0 ? [s, m.next] : [m.next, s], [x, y] = L.forward(from.word, m.g, to.values);
      assert.equal(m.g.length, from.values.length);
      assert.deepEqual([plain(x), plain(y)], [plain(from), plain(to)], m.id);
      assert.deepEqual(plain(L.list(m.next)), plain(L.list(s)));
      todo.push(plain(m.next));
    }
  }
  assert.ok(seen.size > 50);
});

/* Numbers in the text and the exercises */
test('co-Yoneda on phone → cloud ← laptop', () => {
  const F = { phone: ['1', '2'], laptop: ['x', 'y', 'z'], cloud: ['A', 'B', 'C', 'D'] };
  const up = { phone: { 1: 'A', 2: 'B' }, laptop: { x: 'A', y: 'C', z: 'D' } };
  // C(x, cloud) has one arrow for each x. Gluing along an upload u at (id, v): (u, v) ~ (id, F u v).
  const items = Object.entries(F).flatMap(([p, xs]) => xs.map(v => `${p}:${v}`));
  const pairs = Object.entries(up).flatMap(([p, m]) => Object.entries(m).map(([v, w]) => [`${p}:${v}`, `cloud:${w}`]));
  const c = L.classes(items, pairs);
  assert.deepEqual([items.length, pairs.length, c.length], [9, 5, 4]);
  assert.ok(c.every(k => k.filter(x => x.startsWith('cloud')).length === 1));
});

test('handover: 7 pairs, 5 journeys', () => {
  const items = ['X:red,silver', 'X:blue,silver', 'X:red,road+gold', 'X:blue,road+gold', 'Y:red+road,gold', 'Y:blue+road,gold', 'Y:green,gold'];
  const c = L.classes(items, [['X:red,road+gold', 'Y:red+road,gold'], ['X:blue,road+gold', 'Y:blue+road,gold']]);
  assert.deepEqual([items.length, c.length], [7, 5]);
});

test('fixed points do not depend on the order of composition', () => {
  const fns = (n, m) => (n === 0 ? [[]] : fns(n - 1, m).flatMap(f => Array.from({ length: m }, (_, i) => [...f, i])));
  const fix = k => k.filter((y, i) => y === i).length, comp = (g, f) => f.map(i => g[i]);
  for (const f of fns(2, 3)) for (const h of fns(3, 2)) assert.equal(fix(comp(h, f)), fix(comp(f, h)));
  // functions on three things, up to fg ~ gf (including round trips through sets of size 1 and 2)
  const all = fns(3, 3), pairs = [];
  for (const n of [1, 2, 3]) for (const f of fns(3, n)) for (const g of fns(n, 3)) if (n === 3) pairs.push([comp(g, f).join(''), comp(f, g).join('')]);
  assert.equal(L.classes(all.map(k => k.join('')), pairs).length, 6);
});
