import test from 'node:test';
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import vm from 'node:vm';

const ctx = { window: {}, structuredClone, console };
vm.runInNewContext(readFileSync(new URL('../../src/widgets/I/1.1.js', import.meta.url), 'utf8'), ctx);
const L = ctx.window.CatsLogic1_1;
const S = part => L.SCENARIOS.find(s => s.name.includes(part));
const counts = part => ({ ...L.countSchedules(S(part)) });
const play = (s, schedule) => [...schedule].reduce((st, t) => L.step(s, st, 'AB'.indexOf(t)), L.start(s));

test('schedule counts agree with the text', () => {
  assert.deepEqual(counts('No lock'), { good: 2, wrong: 18, deadlock: 0 });
  assert.deepEqual(counts('around the whole'), { good: 2, wrong: 0, deadlock: 0 });
  assert.equal(counts('same order').deadlock, 0);
  assert.equal(counts('same order').wrong, 0);
  assert.ok(counts('opposite').deadlock > 0 && counts('opposite').wrong === 0);
  const each = counts('every access');
  assert.ok(each.wrong > 0 && each.good > 0 && each.deadlock === 0);
});

test('particular schedules', () => {
  const s = S('No lock');
  assert.equal(play(s, 'AAABBB').vars.cell, 2);
  assert.equal(play(s, 'ABABAB').vars.cell, 1);
  assert.equal(L.stale(s, play(s, 'ABAA'), 1), true);
  assert.equal(L.stale(s, play(s, 'AAAB'), 1), false);
  assert.equal(L.verdictOf(S('opposite'), play(S('opposite'), 'AB')), 'deadlock');
  assert.equal(L.step(S('around the whole'), play(S('around the whole'), 'A'), 1), null);
});

test('a lock is held by at most one thread, and is free at the end', () => {
  for (const s of L.SCENARIOS) {
    const go = st => {
      const next = [0, 1].map(t => L.step(s, st, t)).filter(Boolean);
      if (!next.length && L.verdictOf(s, st) !== 'deadlock') assert.equal(Object.keys(st.held).length, 0);
      next.forEach(go);
    };
    go(L.start(s));
  }
});

test('blocks: types decide what fits', () => {
  assert.equal(L.misfit(['evens', 'squares', 'sum', 'isEven']), -1);
  assert.equal(L.misfit(['sum', 'squares']), 1);
  assert.equal(L.misfit(['double']), 0);
  assert.equal(L.runPipe(['evens', 'squares', 'sum'], [1, 2, 3, 4]), 20);
  for (const g of L.GOALS) assert.equal(L.misfit(g.pipe), -1);
});

test('blocks: pipelines that agree, and blocks that do nothing', () => {
  assert.ok(L.samePipe(['evens', 'squares'], ['squares', 'evens']));
  assert.ok(!L.samePipe(['evens', 'sum'], ['squares', 'sum']));
  assert.deepEqual([...L.idle(['squares', 'count'])], [0]);
  assert.deepEqual([...L.idle(['evens', 'squares', 'sum'])], []);
});

test('forgetting details', () => {
  const n = (...keep) => L.groups(keep).length;
  assert.deepEqual([n('text'), n('answers', 'time'), n('answers'), n('answers', 'type'), n('type', 'time'), n('type'), n('time'), n()], [8, 6, 3, 3, 4, 2, 2, 1]);
  assert.ok(L.answerable(['answers'], 'type'));
  assert.ok(!L.answerable(['type'], 'answers'));
  assert.ok(!L.answerable(['answers'], 'time'));
  assert.ok(L.answerable(['text'], 'time'));
});
