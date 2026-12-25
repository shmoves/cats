import test from 'node:test';
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import vm from 'node:vm';

const ctx = { window: { CatsUI: { register() {} } }, console };
vm.runInNewContext(readFileSync(new URL('../../src/widgets/I/10.1.js', import.meta.url), 'utf8'), ctx);
const L = ctx.window.CatsLogic10_1;
const plain = x => JSON.parse(JSON.stringify(x));
const same = (a, b, msg) => assert.deepEqual(plain(a), plain(b), msg);

test('every monad of the anatomy widget satisfies the three laws and naturality', () => {
  for (const [name, M] of Object.entries(L.MONADS)) {
    const fs = Object.values(M.funs).map(f => f.run), fish = (f, g) => x => M.join(M.map(g, f(x)));
    for (const x of M.inputs) for (const f of fs) {
      same(fish(M.ret, f)(x), f(x), name);
      same(fish(f, M.ret)(x), f(x), name);
      same(M.join(M.ret(f(x))), f(x), name);
      for (const g of fs) {
        const mm = M.map(g, f(x)), k = n => 3 * n + 1;
        same(M.map(k, M.join(mm)), M.join(M.map(m => M.map(k, m), mm)), name);
        for (const h of fs) {
          same(fish(fish(f, g), h)(x), fish(f, fish(g, h))(x), name);
          const mmm = M.map(m => M.map(h, m), mm);
          same(M.join(M.join(mmm)), M.join(M.map(M.join, mmm)), name);
        }
      }
    }
  }
});

test('anatomy: values shown in the text', () => {
  same(L.anatomy('Option', 'half', 'pred', 8).text, { fa: 'some 4', mapped: 'some (some 3)', out: 'some 3' });
  same(L.anatomy('Option', 'half', 'pred', 0).text, { fa: 'some 0', mapped: 'some none', out: 'none' });
  same(L.anatomy('Option', 'half', 'pred', 1).text, { fa: 'none', mapped: 'none', out: 'none' });
  same(L.anatomy('Logged', 'double', 'addOne', 4).text, { fa: '(8, "double ")', mapped: '((9, "addOne "), "double ")', out: '(9, "double addOne ")' });
  same(L.anatomy('List', 'around', 'below', 2).text, { fa: '[1, 3]', mapped: '[[0], [0, 1, 2]]', out: '[0, 0, 1, 2]' });
  assert.equal(L.anatomy('Except', 'half', 'twelveOver', 0).text.mapped, 'ok (error "twelveOver: 0 does not divide 12")');
});

test('state: threading, and the mistake', () => {
  const t = (steps, s, w) => { const r = L.thread(steps, s, w); return [r.result, r.final]; };
  const three = ['ticket', 'ticket', 'ticket'];
  same(t(three, 0, 'new'), [6, 3]);
  same(t(three, 10, 'new'), [36, 13]);
  same(t(three, 0, 'old'), [3, 1]);
  same(t(['ticket', 'set', 'ticket'], 0, 'new'), [12, 11]);
  same(t(['get', 'ret', 'get'], 5, 'old'), t(['get', 'ret', 'get'], 5, 'new'));
  assert.match(L.programs(three, 0, 'old').hand, /let \(y, s₂\) := ticket s₀/);
  assert.equal(L.programs(['ticket', 'set', 'get'], 0, 'new').do, 'do\n  let x ← ticket\n  set 10\n  let z ← get\n  return x + z');
});

test('state: the explanation of an invisible mistake is right', () => {
  const ks = Object.keys(L.STEPS);
  for (const a of ks) for (const b of ks) for (const c of ks) for (const s of [0, 5, 10]) {
    const p = L.thread([a, b, c], s, 'new'), q = L.thread([a, b, c], s, 'old');
    if (p.result !== q.result || p.final !== q.final) continue;
    const still = [a, b].every(k => L.STEPS[k].run(s)[1] === s);
    // otherwise some step changed the state, and every step after a change ignores what it is given
    const later = [b, c].filter((k, i) => p.rows[i + 1].given !== s);
    assert.ok(still || later.every(k => k === 'set' || k === 'ret'), `${a} ${b} ${c} ${s}`);
  }
});

test('laws of join on lists: two lawful joins, and independent failures', () => {
  const holds = (j, r) => L.LAWS.map(l => L.check(j, r, l) === null);
  assert.equal(L.POOL.deep.length, 183);
  same(holds('concat', 'one'), [true, true, true]);
  same(holds('strict', 'one'), [true, true, true]);
  same(holds('first', 'one'), [true, true, false]);
  same(holds('reversed', 'one'), [false, true, false]);
  same(holds('robin', 'one'), [false, true, true]);
  for (const j of Object.keys(L.JOINS)) for (const r of ['two', 'none']) assert.ok(holds(j, r).includes(false), `${j} ${r}`);
});

test('pairs: 16 ways to pick two of four places, one lawful', () => {
  const good = [];
  for (let i = 0; i < 4; i++) for (let j = 0; j < 4; j++) {
    const join = pp => [pp.flat()[i], pp.flat()[j]], ret = a => [a, a], x = [[[1, 2], [3, 4]], [[5, 6], [7, 8]]];
    if (L.eq(join(ret([1, 2])), [1, 2]) && L.eq(join([1, 2].map(ret)), [1, 2]) && L.eq(join(join(x)), join(x.map(join)))) good.push([i, j]);
  }
  same(good, [[0, 3]]);
});
