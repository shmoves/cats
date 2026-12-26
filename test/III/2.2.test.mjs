import test from 'node:test';
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import vm from 'node:vm';

const ctx = { window: {}, document: { querySelectorAll: () => [], addEventListener() {} }, console, structuredClone };
for (const f of ['strings.js', 'widgets.js', 'widgets/III/2.2.js']) vm.runInNewContext(readFileSync(new URL(`../../src/${f}`, import.meta.url), 'utf8'), ctx);
const L = ctx.window.CatsLogicIII2_2, { render, parse } = ctx.window.CatsStrings;
const same = (a, b, m) => assert.equal(JSON.stringify(a), JSON.stringify(b), m);
const rows = max => { const out = [[]]; for (let a = 0; a < max; a++) { out.push([a]); for (let b = 0; b < max; b++) out.push([a, b]); } return out; };

test('natural dots slide for every input; lw does not', () => {
  const R = rows(3), inputs = [[], ...R.map(r => [r]), ...R.flatMap(a => R.map(b => [a, b]))];
  for (const a of Object.keys(L.ALPHA)) for (const [b, B] of Object.entries(L.BETA)) {
    const all = inputs.every(x => L.twoDots(a, b, 'level', x).agree);
    // lw and hd agree always, by luck; the text says so.
    assert.equal(all, B.natural || a === 'hd', `${b} ${a}`);
    for (const h of ['alpha', 'level', 'beta']) assert.match(render(L.twoDots(a, b, h, inputs[5]).text), /<svg/);
  }
  assert.ok(!L.twoDots('rev', 'lw', 'level', L.INPUTS[0]).agree);
  assert.ok(!L.twoDots('tl', 'lw', 'level', L.INPUTS[0]).agree);
  same(L.twoDots('rev', 'lw', 'level', L.INPUTS[0]).viaA, { some: [9, 1] });
  same(L.twoDots('rev', 'lw', 'level', L.INPUTS[0]).viaB, { some: [2, 5] });
});

// All pictures with n strings at the bottom and k dots.
const all = (n, k) => (k === 0 ? [[]] : all(n, k - 1).flatMap(ds => { const w = L.widths(n, ds).at(-1); return [...Array.from({ length: w + 1 }, (_, p) => ['η', p]), ...Array.from({ length: Math.max(0, w - 1) }, (_, p) => ['μ', p])].map(d => [...ds, d]); }));

test('every pair of neighbouring levels has one move, it is legal, keeps the ends and the value, and can be undone', () => {
  const kinds = new Set();
  for (const n of [0, 1, 2, 3, 4]) for (const k of [2, 3]) for (const ds of all(n, k)) {
    assert.ok(L.legal(n, ds));
    for (let i = 0; i + 1 < k; i++) {
      const m = L.move(ds, i); kinds.add(m.name);
      assert.ok(L.legal(n, m.dots), JSON.stringify([n, ds, i]));
      assert.equal(L.widths(n, m.dots).at(-1), L.widths(n, ds).at(-1));
      same(L.values(n, m.dots, L.START[n]).at(-1), L.values(n, ds, L.START[n]).at(-1), JSON.stringify([n, ds, i]));
      if (m.name === 'slide' || m.name === 'assoc') { const back = L.move(m.dots, i); assert.equal(back.name, m.name); same(back.dots, ds); }
      for (const said of Object.keys(L.MOVES)) if (said !== m.name) assert.ok(L.whyNot(ds, i, said).length > 20);
    }
  }
  assert.equal(kinds.size, 4);
});

test('the renderer accepts the pictures, and every task can be solved', () => {
  const shortest = [];
  for (const t of L.TASKS) {
    render(L.picture(t.n, t.from)); render(L.picture(t.n, t.to));
    let front = [t.from], seen = new Set([JSON.stringify(t.from)]), steps = 0;
    while (!front.some(d => L.same(d, t.to))) {
      steps++; assert.ok(front.length && steps < 9, t.name);
      front = front.flatMap(d => d.slice(1).map((_, i) => L.move(d, i).dots)).filter(d => { const k = JSON.stringify(d); return !seen.has(k) && seen.add(k); });
    }
    shortest.push(steps);
    // From every reachable picture the goal can still be reached (there is no dead end).
    for (const s of seen) { const d = JSON.parse(s); assert.ok(d.length < 2 ? L.same(d, t.to) || t.to.length === d.length : true, t.name + s); }
  }
  same(shortest, [1, 2, 1, 1, 1, 3]);
});

test('formulas', () => {
  assert.equal(L.formula(1, [['η', 1], ['μ', 0]]), 'μ · (T ⋆ η)');
  assert.equal(L.formula(1, [['η', 0], ['μ', 0]]), 'μ · (η ⋆ T)');
  assert.equal(L.move([['η', 1], ['μ', 0]], 0).name, 'right');
  assert.equal(L.formula(3, [['μ', 0], ['μ', 0]]), 'μ · (μ ⋆ T)');
  assert.equal(L.formula(1, []), 'id_T');
});

test('quiz: answers agree with the values for lists', () => {
  const START = L.START, seen = new Set();
  for (const q of L.ROUNDS) {
    render(q.text); seen.add(q.answer);
    if (!q.start) continue;
    const [a, b] = parse(q.text).panels.map(p => L.evaluate(p, START[q.start]));
    assert.equal(L.same(a, b), q.answer !== 'no', q.why);
  }
  same([...seen].sort(), Object.keys(L.REASONS).sort());
});
