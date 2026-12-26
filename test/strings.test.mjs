import test from 'node:test';
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import vm from 'node:vm';

const ctx = vm.createContext({ window: {} });
vm.runInContext(readFileSync(new URL('../src/strings.js', import.meta.url), 'utf8'), ctx);
const { render } = ctx.window.CatsStrings;
const adj = 'functor L : C -> D\nfunctor R : D -> C\n';

test('a snake is a legal picture, and both sides have the same ends', () => {
  assert.match(render(`${adj}start L\nL [η: -> R L]\n[ε: L R -> ] L\n= pull\nstart L`), /<svg/);
  assert.match(render(`${adj}start R\n[η: -> R L] R\nR [ε: L R -> ]\n= pull\nstart R`), /<svg/);
});
test('strings that do not fit are refused', () => {
  assert.throws(() => render('start L\nL [η: -> R L]\n[ε: R L -> ] L'), /expected the string R/);
  assert.throws(() => render('start T T\n[μ: T T -> T] T'), /expected the string T, but found nothing/);
  assert.throws(() => render('start T T\nT'), /not mentioned/);
  assert.throws(() => render('start T T\n[μ: T T -> T]\n= wrong\nstart T'), /different ends/);
});
test('functors that cannot be composed are refused', () => {
  assert.throws(() => render(`${adj}start L L`), /L starts in C, but the region on its right is D/);
  assert.throws(() => render(`${adj}start L\nL [bad: -> R]`), /region/);
});
test('strings never cross or touch', () => {
  const svg = render('start T T T\n[μ: T T -> T] T\n[μ: T T -> T]\n= assoc\nstart T T T\nT [μ: T T -> T]\n[μ: T T -> T]');
  const xs = [...svg.matchAll(/<text x="([\d.]+)" y="[\d.]+">T</g)].map(m => +m[1]);
  assert.equal(xs.length, 8);
  assert.ok(xs[1] - xs[0] >= 57.9 && xs[2] - xs[1] >= 57.9);
});
test('unknown lines are refused', () => assert.throws(() => render('start T\n[μ: T'), /cannot read/));
test('a long name on the last string stays inside the picture', () => {
  const svg = render('start F\n[flatten: F -> G]');
  const width = +svg.match(/viewBox="0 0 ([\d.]+)/)[1], x = +svg.match(/class="dot" x="([\d.]+)"/)[1];
  assert.ok(x + 4.5 * 'flatten'.length <= width);
});
test('a picture without strings is one region', () => {
  const svg = render(`${adj}start\n[η: -> R L]\n[ε′: R L -> ]\n= nothing left\nstart`);
  assert.equal([...svg.matchAll(/class="reg"[^>]*>C</g)].length, 2);
});
