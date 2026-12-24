import test from 'node:test';
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import vm from 'node:vm';

const ctx = { window: {}, document: { querySelectorAll: () => [], addEventListener() {} }, console };
vm.runInNewContext(readFileSync(new URL('../src/widgets.js', import.meta.url), 'utf8'), ctx);
const L = ctx.window.CatsLogic;
const count = (n, m) => [...L.functions(n, m)].length;

test('there are m^n functions, including the empty cases', () => {
  assert.equal(count(2, 3), 9);
  assert.equal(count(0, 3), 1);
  assert.equal(count(0, 0), 1);
  assert.equal(count(3, 0), 0);
});

test('every built-in category satisfies the category laws', () => {
  for (const c of L.CATEGORIES) assert.equal(L.category(c).lawErrors().join(), '', c.name);
});

test('epi, mono and iso verdicts', () => {
  const get = part => L.category(L.CATEGORIES.find(c => c.name.includes(part)));
  const facts = (C, f) => [!C.epiFailures(f).length, !C.monoFailures(f).length, !!C.inverse(f)].join();
  assert.equal(facts(get('One arrow'), 'f'), 'true,true,false');
  assert.equal(facts(get('fork'), 'f'), 'false,true,false');
  assert.equal(facts(get('inverses'), 'f'), 'true,true,true');
  assert.equal(facts(get('Bool'), 'not'), 'true,true,true');
  assert.equal(facts(get('Bool'), 'true'), 'false,false,false');
  assert.equal(facts(get('section'), 'r'), 'true,false,false');
  assert.equal(facts(get('section'), 's'), 'false,true,false');
});

test('for functions out of a 3-element set, surjective = not fooled by any C of size 2', () => {
  for (const f of L.functions(3, 3)) {
    const surjective = new Set(f).size === 3;
    assert.equal(L.epiCount(f, 3, 2).fooled === 0, surjective);
    assert.equal(L.epiCount(f, 3, 1).fooled, 0);
  }
});

test('counting inverses', () => {
  assert.deepEqual({ ...L.inverseCount([1, 2, 0], 3) }, { total: 27, left: 1, right: 1, both: 1 });
  assert.deepEqual({ ...L.inverseCount([0, 0, 1], 2) }, { total: 9, left: 0, right: 2, both: 0 });
  assert.deepEqual({ ...L.inverseCount([0, 2], 3) }, { total: 8, left: 2, right: 0, both: 0 });
  assert.deepEqual({ ...L.inverseCount([0, 0, 2], 3) }, { total: 27, left: 0, right: 0, both: 0 });
});
