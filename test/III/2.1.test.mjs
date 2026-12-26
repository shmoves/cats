import test from 'node:test';
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import vm from 'node:vm';

const ctx = { window: {}, document: { querySelectorAll: () => [], addEventListener() {} }, console, structuredClone };
for (const f of ['strings.js', 'widgets.js', 'widgets/III/2.1.js']) vm.runInNewContext(readFileSync(new URL(`../../src/${f}`, import.meta.url), 'utf8'), ctx);
const L = ctx.window.CatsLogic2_1, render = ctx.window.CatsStrings.render;
const same = (a, b) => assert.equal(JSON.stringify(a), JSON.stringify(b));
const count = (svg, re) => [...svg.matchAll(re)].length;

test('old and new picture have the same parts, for every choice', () => {
  for (const right of [1, 2, 3]) for (const left of [0, 1, 2, 3]) {
    const s = L.strings(right, left), p = L.parts(right, left), svg = render(s.text);
    assert.equal(count(svg, /<polyline/g), p.functors.length);
    assert.equal(count(svg, /<circle/g), p.transformations.length);
    same([...s.wires].sort(), [...p.functors].sort());
    same([...s.dots].sort(), [...p.transformations].sort());
    // Marking works on every part, and changes something.
    for (const x of [...p.categories, ...p.functors, ...p.transformations]) {
      assert.notEqual(L.mark(svg, s, x), svg, x);
      for (const mode of ['old', 'both']) assert.notEqual(L.oldSvg(right, left, { mode, pick: x }), L.oldSvg(right, left, { mode }), x);
    }
    const old = L.oldSvg(right, left);
    assert.equal(count(old, /marker-end/g), p.functors.length);
    assert.equal(count(old, /⇑/g), p.transformations.length);
  }
});

test('the wires are listed in the order in which they are drawn', () => {
  // The n-th polyline belongs to the n-th name: compare the labels at the bottom and in the middle.
  same(L.strings(3, 1).wires, ['G', 'F', 'F′', 'F″']);
  same(L.strings(2, 3).wires, ['G', 'F', 'G′', 'F′', 'G″']);
  same(L.strings(2, 3).dots, ['β', 'α', 'β′']);
});

test('every picture of the translation quiz is legal, and every option is shown once', () => {
  for (const q of L.ROUNDS) {
    if (q.strings) assert.match(render(q.strings), /<svg/);
    same([...q.show].sort(), [0, 1, 2]);
    assert.equal(q.options.length, 3);
    for (const o of q.options) { assert.ok(o.why); if (o.strings) assert.match(render(o.strings), /<svg/); else assert.ok(o.text || o.old); }
  }
});

test('building: legal steps are drawn by the renderer, refused ones are refused by it too', () => {
  for (const [name, w] of Object.entries(L.WORLDS)) {
    const decl = Object.entries(w.functors).map(([f, [a, b]]) => `functor ${f} : ${a} -> ${b}`).join('\n');
    const strips = Object.keys(w.functors).flatMap(a => [[a], ...Object.keys(w.functors).map(b => [a, b])]);
    for (const s of strips) {
      const fits = !L.tryStrip(name, s).error, draw = () => render(`${decl}\nstart ${s.join(' ')}`);
      if (!fits) { assert.throws(draw, /the region on its right/); continue; }
      draw();
      for (const dot of Object.keys(w.dots)) for (let at = 0; at < s.length; at++) {
        const r = L.place(name, s, dot, at), d = w.dots[dot];
        if (r.error) assert.throws(() => render(`${decl}\nstart ${s.join(' ')}\n${[...s.slice(0, at), `[${dot}: ${d.in.join(' ')} -> ${d.out.join(' ')}]`, ...s.slice(at + d.in.length)].join(' ')}`), /expected the string/);
        else assert.match(render(L.run(name, s, [{ dot, at }]).text), /<svg/);
      }
    }
  }
});

test('all tasks can be done, and the values are right', () => {
  const go = (start, steps) => L.run('lists', start.split(' '), steps.map(([dot, at]) => ({ dot, at })));
  const end = r => [r.levels.at(-1).strip.join(' '), L.show(r.levels.at(-1).value)];
  same(L.show(L.sample(['L', 'L'])), '[[1, 2, 3], []]');
  same(end(go('L L', [['fl', 0], ['hd', 0]])), ['O', 'some 1']);
  assert.equal(end(go('P L', [['two', 0], ['fl', 0]]))[0], 'L');
  assert.equal(end(go('O L', [['li', 0], ['fl', 0]]))[0], 'L');
  assert.equal(end(go('L L L', [['fl', 1], ['fl', 0]]))[0], 'L');
  same(end(go('L L L', [['fl', 1], ['fl', 0]])), end(go('L L L', [['fl', 0], ['fl', 0]])));
  same(L.show(go('L L', [['hd', 1]]).levels[1].value), '[some 1, none]');
  assert.equal(L.type(['L', 'O']), 'List (Option ℕ)');
  assert.equal(L.formula(['L', 'L'], go('L L', [['hd', 1], ['li', 1], ['fl', 0]]).formulas), 'fl · (id_L ⋆ li) · (id_L ⋆ hd)');
  assert.equal(L.formula(['L', 'L'], []), 'id_L ⋆ id_L');
  assert.equal(L.run('regions', ['G', 'F'], [{ dot: 'γ', at: 0 }]).levels[1].strip.join(), 'H');
  assert.match(L.run('regions', ['G', 'F'], [{ dot: 'α', at: 1 }, { dot: 'γ', at: 0 }]).error, /takes G and F/);
});
