import test from 'node:test';
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import vm from 'node:vm';

const ctx = { window: { CatsUI: { register() {} } }, document: {}, console };
vm.runInNewContext(readFileSync(new URL('../../src/widgets/I/8.2.js', import.meta.url), 'utf8'), ctx);
const L = ctx.window.CatsLogic8_2, p = L.parse;

function* allChoices(cells) {
  if (cells.some(c => !c.values.length)) return;
  const f = cells.map(() => 0);
  for (;;) {
    yield [...f];
    let i = f.length - 1;
    while (i >= 0 && ++f[i] === cells[i].values.length) f[i--] = 0;
    if (i < 0) return;
  }
}

test('laws of exponents: both formulas give the number of choices, and both readings are one-to-one', () => {
  for (const law of Object.keys(L.LAWS)) for (let A = 0; A < 4; A++) for (let B = 0; B < 3; B++) for (let C = 0; C < 3; C++) {
    const s = { A, B, C }, n = L.total(law, s);
    for (const side of L.formula(law, s)) assert.equal(eval(side.replaceAll('^', '**').replaceAll('×', '*')), n, `${side}`);
    const all = [...allChoices(L.cells(law, s))].map(c => L.readings(law, s, c));
    assert.equal(all.length, n);
    for (const k of ['left', 'right']) assert.equal(new Set(all.map(r => JSON.stringify(r[k]))).size, n, `${law} ${k}`);
  }
});

test('formulas are parsed and printed', () => {
  assert.equal(L.show(p('P & Q > Q | P')), 'P ∧ Q → Q ∨ P');
  assert.equal(L.show(p('(P > Q) > R')), '(P → Q) → R');
  assert.equal(L.show(p('P > (Q > R)')), 'P → Q → R');
  assert.equal(L.show(p('~~(P | ~P)')), '¬ ¬ (P ∨ ¬ P)');
  assert.equal(L.show(p('~P & T'), 'arrows'), '(P ⇒ 0) × 1');
  for (const bad of ['', 'P &', '(P', 'P Q']) assert.throws(() => p(bad));
});

test('the decision procedure agrees with known results', () => {
  const yes = ['P > P', 'P & Q > Q & P', '~~(P | ~P)', '~~~P > ~P', 'F > P', '~(P | Q) > ~P & ~Q', '~P & ~Q > ~(P | Q)', '(P | Q > R) > (P > R) & (Q > R)', '~~(P > Q) > (~~P > ~~Q)', '~~(~~P > P)', '((P > F) > P) > ~~P', '(P | ~P) > (~~P > P)', '~~(((P > Q) > P) > P)', '~~(P & Q) > ~~P & ~~Q'];
  const classical = ['P | ~P', '~~P > P', '((P > Q) > P) > P', '(P > Q) | (Q > P)', '~P | ~~P', '~(P & Q) > ~P | ~Q', '(P > Q) > ~P | Q', '(P > Q | R) > (P > Q) | (P > R)', '(~Q > ~P) > (P > Q)', '(~P > Q | R) > (~P > Q) | (~P > R)'];
  const no = ['P', 'P | Q > P', '(P > Q) > (Q > P)', 'P > P & Q', 'F', '(P > Q) > Q', '(P > (Q > R)) > ((P > Q) > R)'];
  for (const f of yes) assert.equal(L.verdictOf(p(f)), 'program', f);
  for (const f of classical) assert.equal(L.verdictOf(p(f)), 'classical', f);
  for (const f of no) assert.equal(L.verdictOf(p(f)), 'false', f);
});

// Small random formulas, reproducible.
let seed = 7;
const rnd = n => (seed = (seed * 1103515245 + 12345) % 2147483648, Math.floor(seed / 65536) % n);
const formula = d => (d === 0 || rnd(5) === 0 ? ['P', 'Q', 'R', 'F', 'T'][rnd(rnd(3) ? 3 : 5)] : `(${formula(d - 1)}${'&|>>'[rnd(4)]}${formula(d - 1)})`);

test('whatever has a program is true in the truth table, and doubly negated the two agree (Glivenko)', () => {
  for (let i = 0; i < 1500; i++) {
    const f = formula(3), e = p(f);
    if (L.provable([], e)) assert.equal(L.counterRow(e), null, f);
    assert.equal(L.provable([], p(`~~${f}`)), L.counterRow(e) === null, f);
  }
});

// Following only steps that keep every gap fillable must end in a finished program.
const solve = e => {
  let t = L.start(e);
  for (let n = 0; n < 200; n++) {
    const h = L.holes(t)[0];
    if (!h) return t;
    const good = L.moves(h).filter(m => (m.term.kids ?? []).every(L.canFinish));
    if (!good.length) return null;
    t = L.fill(t, good[rnd(good.length)].term);
  }
  return null;
};

test('the builder finishes every solvable task and gets stuck on every other one', () => {
  for (const [name, f] of L.TASKS) {
    const e = p(f);
    if (L.verdictOf(e) === 'program') { const t = solve(e); assert.ok(t, name); assert.ok(!L.print(t).includes('?')); }
    else { assert.equal(solve(e), null, name); assert.equal(L.canFinish(L.start(e)), false); }
  }
});

test('the builder always comes to an end, whatever the reader clicks', () => {
  for (const [name, f] of L.TASKS) for (let run = 0; run < 60; run++) {
    let t = L.start(p(f)), n = 0;
    for (; n < 400; n++) { const h = L.holes(t)[0]; if (!h) break; const ms = L.moves(h); if (!ms.length) break; t = L.fill(t, ms[rnd(ms.length)].term); }
    assert.ok(n < 400, name);
  }
});

test('the quiz contains all three kinds', () => {
  const kinds = L.SORT.map(x => L.verdictOf(p(x.src)));
  assert.deepEqual([...kinds], ['program', 'false', 'classical', 'program', 'program', 'classical', 'false', 'program', 'classical', 'program', 'classical', 'program']);
});

export { L, solve, formula };
