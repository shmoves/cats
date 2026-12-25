import test from 'node:test';
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import vm from 'node:vm';

const ctx = { window: { CatsUI: { register() {} } }, console };
vm.runInNewContext(readFileSync(new URL('../../src/widgets/I/3.2.js', import.meta.url), 'utf8'), ctx);
const L = ctx.window.CatsLogic3_2;
const plain = x => JSON.parse(JSON.stringify(x));
const bits = n => [n & 1, n & 2, n & 4].map(Boolean);

test('subsets of a 3-element set: 27 inclusions, 9 incomparable pairs', () => {
  let below = 0, apart = 0;
  for (let s = 0; s < 8; s++) for (let t = 0; t < 8; t++) {
    const { kind } = L.inclusion(bits(s), bits(t));
    if (kind === 'equal' || kind === 'S in T') below++;
    if (s < t && (kind === 'overlap' || kind === 'disjoint')) apart++;
    assert.equal(kind === 'equal', s === t);
  }
  assert.equal(below, 27);
  assert.equal(apart, 9);
});

test('composing logged functions', () => {
  assert.deepEqual(plain(L.trace('isEven', 'negate', 3)), { p1: [false, 'isEven '], p2: [true, 'not '], out: [true, 'isEven not '] });
  assert.equal(L.trace('isEven', 'halve', 3).out, null);
});

test('identities and associativity hold for all logged functions in the widget', () => {
  const after = (g, f) => ({ from: f.from, to: g.to, run: x => { const [b, s] = f.run(x), [c, t] = g.run(b); return [c, s + t]; } });
  const F = Object.values(L.FUNS), id = t => L.FUNS['id on ' + t];
  const same = (p, q) => { for (const x of L.INPUTS[p.from]) assert.deepEqual(plain(p.run(x)), plain(q.run(x))); };
  for (const f of F) {
    same(after(f, id(f.from)), f);
    same(after(id(f.to), f), f);
    for (const g of F) if (g.from === f.to) for (const h of F) if (h.from === g.to) same(after(h, after(g, f)), after(after(h, g), f));
  }
});

test('each log type is a monoid exactly when its note says so', () => {
  for (const log of L.LOGS) {
    const s = L.study(log);
    assert.equal(!s.clash && s.unit !== null, log.works, log.name);
  }
  const find = part => L.study(L.LOGS.find(l => l.name.includes(part)));
  assert.equal(find('comma').clash, null);
  assert.equal(find('later').left.length, 4);
  assert.equal(find('later').right.length, 0);
  assert.deepEqual(plain(find('subtracted').right), [0]);
  assert.equal(find('averaged').left.length, 0);
});
