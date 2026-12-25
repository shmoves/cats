import test from 'node:test';
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import vm from 'node:vm';

const ctx = { window: {}, document: { querySelectorAll: () => [], addEventListener() {} }, console };
for (const f of ['widgets.js', 'widgets/II/1.1.js']) vm.runInNewContext(readFileSync(new URL('../../src/' + f, import.meta.url), 'utf8'), ctx);
const L = ctx.window.CatsLogic1_1;
const near = (a, b, e = 1e-6) => assert.ok(Math.abs(a - b) < e, `${a} is not ${b}`);

test('the fastest crossing is at 4, longer than the straight line and quicker', () => {
  near(L.bestCrossing(4, 3), 4);
  near(L.bestCrossing(4, 4), 3);
  const ray = L.light(4, 3, 4), line = L.light(4, 3, 3);
  near(ray.time, 5 / 4 + 5 / 3);
  assert.ok(ray.length > line.length && ray.time < line.time);
  for (let x = -5; x < 15; x += 0.1) assert.ok(L.light(4, 3, x).time >= ray.time - 1e-9);
});

test('the two rates are the change in time per small shift, and balance exactly at the ray', () => {
  for (const x of [0, 2, 4, 6]) {
    const r = L.light(4, 3, x), d = 1e-5;
    near((L.light(4, 3, x + d).time - L.light(4, 3, x - d).time) / (2 * d), r.cost - r.saving);
  }
  const r = L.light(4, 3, 4);
  near(r.cost, r.saving);
});

test('the shorter the wave, the less the distant paths matter; the step is fine enough', () => {
  for (const [a, b] of [[4, 3], [4, 4], [3, 4]]) {
    const share = [1, 5, 20].map(t => { const r = L.arrows(a, b, t); return r.off / r.total; });
    assert.ok(share[0] > share[1] && share[1] > share[2] && share[2] < 0.15, share.join());
    const one = L.arrows(a, b, 20), fine = L.arrows(a, b, 20, 0.002);
    near(one.total, fine.total, 0.02);
  }
});

test('the throw 0, 15, 20, 15, 0 obeys the law and has the least action', () => {
  const real = [0, 15, 20, 15, 0];
  assert.equal(L.action(real).total, -250);
  assert.deepEqual([...L.drops(real)], [10, 10, 10]);
  for (let a = -15; a <= 60; a += 5) for (let b = -15; b <= 60; b += 5) for (let c = -15; c <= 60; c += 5) {
    const h = [0, a, b, c, 0], S = L.action(h).total;
    if (h.join() !== real.join()) assert.ok(S > -250);
    for (const k of [1, 2, 3]) assert.ok(L.action(L.obey(h, k)).total <= S);
    let r = h;
    for (let i = 0; i < 30; i++) r = L.obey(r, i % 3 + 1);
    r.forEach((v, i) => near(v, real[i], 0.1));
  }
});

test('a network equals the sum over its open paths', () => {
  const pick = () => Math.floor(Math.random() * 5) - 2;
  for (let i = 0; i < 500; i++) {
    const W = [[[pick(), pick()], [pick(), pick()]], [[pick(), pick()], [pick(), pick()]], [[pick(), pick()]]], input = [pick(), pick()];
    for (const relu of [false, true]) {
      const N = L.network(input, W, relu);
      assert.equal(N.paths.length, 8);
      assert.equal(N.paths.filter(p => p.on).reduce((s, p) => s + p.value, 0) + 0, N.output + 0);
      for (const p of N.paths) assert.equal(p.factors.reduce((a, b) => a * b, 1) + 0, p.value + 0);
    }
  }
});
