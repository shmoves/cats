import test from 'node:test';
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import vm from 'node:vm';

const ctx = { window: {}, document: { querySelectorAll: () => [], addEventListener() {} }, console };
for (const f of ['widgets.js', 'widgets/I/1.2.js']) vm.runInNewContext(readFileSync(new URL('../../src/' + f, import.meta.url), 'utf8'), ctx);
const { CatsLogic: G, CatsLogic1_2: L } = ctx.window;
const plain = x => JSON.parse(JSON.stringify(x));
const puzzle = n => L.PUZZLES[n - 1];

test('no puzzle starts out solved, and the number of solutions is as the text says', () => {
  for (const p of L.PUZZLES) assert.equal(L.check(p).isCategory, false, p.name);
  assert.equal(L.solutions(puzzle(1)).length, 0);
  assert.equal(L.solutions(puzzle(2)).length, 4);
  assert.equal(L.solutions(puzzle(3)).length, 11);
  assert.deepEqual(plain(L.solutions(puzzle(4)).map(t => ['g f', 'f g', 'e e', 'e g', 'f e'].map(k => t[k]))), [['e', 'idB', 'e', 'g', 'f']]);
});

test('puzzle 1 becomes a category with either of the added arrows', () => {
  const p = puzzle(1), arrows = [...p.arrows, ...p.extra], table = { ...p.table };
  for (const h of ['h', 'k']) { table[`${h} idA`] = h; table[`idC ${h}`] = h; }
  assert.equal(L.solutions({ ...p, arrows, table }).length, 2);
});

test('puzzle 2 starts associative with only the identity missing; puzzle 3 fails only associativity', () => {
  const two = L.check(puzzle(2)), three = L.check(puzzle(3));
  assert.deepEqual([two.blank.length, two.wrongEnds.length, two.assoc.length, two.identities[0].id], [0, 0, 0, null]);
  assert.deepEqual([three.blank.length, three.wrongEnds.length, three.identities[0].id], [0, 0, 'id']);
  assert.ok(three.assoc.length > 0);
  // the hint "adding 0, 1, 2 and starting over"
  assert.ok(L.solutions(puzzle(3)).some(t => t['a a'] === 'b' && t['a b'] === 'id' && t['b b'] === 'a'));
  assert.ok(L.solutions(puzzle(3)).some(t => t['a a'] === 'id'));
});

test('wrong ends are reported', () => {
  const p = puzzle(4), r = L.check({ ...p, table: { ...p.table, 'g f': 'f' } });
  assert.deepEqual(plain(r.wrongEnds), [['g', 'f', 'f']]);
});

test('check agrees with CatsLogic.category on every way of filling puzzle 4', () => {
  const p = puzzle(4), names = p.arrows.map(a => a[0]), rest = p.arrows.filter(a => !p.ids.includes(a[0]));
  for (const x of names) for (const y of names) for (const z of ['idA', 'e']) {
    const start = { 'g f': x, 'f g': y, 'e e': z, 'e g': 'g', 'f e': 'f' };
    const C = G.category({ objects: p.objects, arrows: rest, table: start });
    assert.equal(L.check({ ...p, table: { ...p.table, ...start } }).isCategory, C.lawErrors().length === 0, JSON.stringify(start));
  }
});

test('the check never crashes, whatever is in the cells', () => {
  for (const p of L.PUZZLES) for (const cell of p.open) for (const v of ['', ...p.arrows.map(a => a[0])]) L.check({ ...p, table: { ...p.table, [cell]: v } });
});

test('neighbouring bracketings differ by exactly one use of the law', () => {
  const key = s => JSON.stringify(s);
  const moves = s => {
    if (typeof s === 'string') return [];
    const [l, r] = s, out = [...moves(l).map(x => [x, r]), ...moves(r).map(x => [l, x])];
    if (typeof l !== 'string') out.push([l[0], [l[1], r]]);
    if (typeof r !== 'string') out.push([[l, r[0]], r[1]]);
    return out;
  };
  L.SHAPES.forEach((s, i) => assert.deepEqual(moves(s).map(key).sort(), [L.SHAPES[(i + 1) % 5], L.SHAPES[(i + 4) % 5]].map(key).sort()));
});

test('bracket results', () => {
  const distinct = op => new Set(L.brackets(op, L.OPS[op].start).results).size;
  for (const [k, o] of Object.entries(L.OPS)) assert.equal(distinct(k) === 1, o.associative, k);
  assert.deepEqual(plain(L.brackets('minus', ['9', '4', '3', '1']).results), [1, 3, 7, 9, 7]);
  assert.equal(L.brackets('minus', ['9', '', '3', '1']), null);
  assert.equal(L.brackets('plus', ['1.5', '2', '3', '4']), null);
  assert.equal(L.brackets('join', ['1', '2', '3', '4']).results[0], '1234');
});

/* Claims made in the text and in the solutions of the exercises. */

// All tables over the given arrows, identities filled in, that satisfy the laws.
const tables = (objects, arrows) => {
  const ids = objects.map(o => ['id' + o, o, o]), all = [...ids, ...arrows], table = {}, open = [];
  for (const [g, f] of L.pairs(all)) if (g.startsWith('id')) table[`${g} ${f}`] = f; else if (f.startsWith('id')) table[`${g} ${f}`] = g; else open.push(`${g} ${f}`);
  return L.solutions({ objects: objects.map(o => [o]), arrows: all, table, open });
};
test('exercise "Which graphs can become categories?"', () => {
  assert.equal(tables(['A', 'B'], []).length, 1);
  assert.equal(tables(['A', 'B', 'C'], [['f', 'A', 'B'], ['g', 'B', 'C']]).length, 0);
  assert.equal(tables(['A', 'B'], [['f', 'A', 'B'], ['g', 'B', 'A']]).length, 1);
  assert.equal(tables(['X'], [['a', 'X', 'X']]).length, 2);
  assert.equal(tables(['A', 'B'], [['f1', 'A', 'B'], ['f2', 'A', 'B'], ['g', 'B', 'A']]).length, 0);
});

test('exercise "Bottom": 11 of the 27 functions are possible programs', () => {
  let n = 0; // 0 is bottom, 1 true, 2 false
  for (const f of G.functions(3, 3)) if (f[0] === 0 || f.every(v => v === f[0])) n++;
  assert.equal(n, 11);
});

test('functions from a 3-element set to itself: 27, of which 6 rearrange', () => {
  const all = [...G.functions(3, 3)];
  assert.equal(all.length, 27);
  assert.equal(all.filter(f => new Set(f).size === 3).length, 6);
  // exactly one of them leaves every other function unchanged
  assert.equal(all.filter(e => all.every(f => G.same(G.compose(e, f), f) && G.same(G.compose(f, e), f))).length, 1);
});

test('the table of "Read the table" is a category in which u and w are the identities', () => {
  const rows = { u: 'u . . x', v: '. v v .', w: '. v w .', x: '. x x .' }, table = {};
  for (const [g, row] of Object.entries(rows)) row.split(' ').forEach((r, i) => { if (r !== '.') table[`${g} ${'uvwx'[i]}`] = r; });
  const arrows = [['u', 'U', 'U'], ['v', 'W', 'W'], ['w', 'W', 'W'], ['x', 'W', 'U']];
  assert.deepEqual(L.pairs(arrows).map(p => p.join(' ')).sort(), Object.keys(table).sort());
  const r = L.check({ objects: [['U'], ['W']], arrows, table });
  assert.equal(r.isCategory, true);
  assert.equal(r.identities.map(i => i.id).join(), 'u,w');
});
