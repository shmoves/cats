// Lecture III 5.2: wirings, the theory of monoids, collapsing. Pure logic first, tested in test/III/5.2.test.mjs.
window.CatsLogicIII5_2 = (() => {
  /* ---- Wirings: f[i] is the input that output i reads ---- */
  const rewire = (f, v) => f.map(i => v[i]);
  const compose = (f, g) => g.map(i => f[i]);                       // first the wiring f, then g, as one function
  const readers = (f, m) => Array.from({ length: m }, (_, j) => f.flatMap((k, i) => (k === j ? [i] : [])));
  const describe = (f, m) => {
    const r = readers(f, m), dup = r.flatMap((x, j) => (x.length > 1 ? [j] : [])), drop = r.flatMap((x, j) => (x.length ? [] : [j]));
    const n = f.length, increasing = f.every((k, i) => !i || f[i - 1] < k), id = n === m && f.every((k, i) => k === i);
    let name;
    if (n === 0) name = m === 0 ? 'the identity of 0' : 'the only arrow to 0';
    else if (id) name = `the identity of ${m}`;
    else if (n === 1) name = `projection number ${f[0]}`;
    else if (!dup.length && !drop.length) name = m === 2 ? 'the swap' : 'a permutation of the places';
    else if (m === 1) name = 'a diagonal: it duplicates the only input';
    else if (!dup.length && increasing) name = 'an arrow that keeps some places, in their order';
    else if (!dup.length) name = 'an arrow that keeps some places and reorders them';
    else name = drop.length ? 'an arrow that duplicates some inputs and drops others' : 'an arrow that duplicates and drops nothing';
    return { name, dup, drop, iso: !dup.length && !drop.length };
  };

  /* ---- Words: arrays of letters 0, 1, 2 ---- */
  const plug = (t, g) => t.flatMap(i => g[i]);
  const show = (w, letters) => (w.length ? w.map(i => letters[i]).join('') : 'e');
  const words = (letters, max) => { let all = [[]], last = [[]]; for (let k = 0; k < max; k++) { last = last.flatMap(w => Array.from({ length: letters }, (_, i) => [...w, i])); all = all.concat(last); } return all; };

  /* ---- Monoids. `probe`: pairs that are enough to tell the functions of two words apart ---- */
  const cross = xs => xs.flatMap(a => xs.map(b => [a, b]));
  const MODELS = {
    plus: { name: 'ℤ with plus', one: 0, mul: (a, b) => a + b, v: [3, 2, 10], probe: [[1, 0], [0, 1]], why: 'Only the number of each letter counts: a x’s and b y’s give a·x + b·y.' },
    times: { name: 'ℤ with times', one: 1, mul: (a, b) => a * b, v: [3, 2, 10], probe: [[2, 3]], why: 'Only the number of each letter counts: a x’s and b y’s give the a-th power of x times the b-th power of y.' },
    strings: { name: 'strings', one: '', mul: (a, b) => a + b, v: ['ab', 'c', 'd'], probe: [['a', 'b']], why: 'With x = “a” and y = “b” the value is the word itself. So nothing is glued.' },
    max: { name: '{0, 1} with maximum', one: 0, mul: Math.max, v: [1, 0, 1], probe: cross([0, 1]), why: 'Only which letters occur counts.' },
    xor: { name: '{0, 1} modulo 2', one: 0, mul: (a, b) => (a + b) % 2, v: [1, 0, 1], probe: cross([0, 1]), why: 'Only whether a letter occurs an odd or an even number of times counts.' },
    first: { name: 'first one wins', one: 'e', mul: (a, b) => (a === 'e' ? b : a), v: ['e', 'b', 'a'], probe: cross(['e', 'a', 'b']), why: 'The set is {e, a, b}, and the first factor that is not e wins. Only the order of first occurrences counts.' },
    point: { name: 'one element', one: '*', mul: () => '*', v: ['*', '*', '*'], probe: [['*', '*']], why: 'There is one function into a set with one element.' },
  };
  const value = (m, w, v) => w.reduceRight((acc, i) => m.mul(v[i], acc), m.one);
  const key = (m, w) => JSON.stringify(m.probe.map(p => value(m, w, p)));
  const classes = (id, ws) => { const out = new Map(); for (const w of ws) { const k = key(MODELS[id], w); out.set(k, [...(out.get(k) || []), w]); } return [...out.values()]; };
  const LAWS = [['xy', 'yx', [0, 1], [1, 0]], ['xx', 'x', [0, 0], [0]], ['xx', 'e', [0, 0], []], ['xxx', 'x', [0, 0, 0], [0]]];
  const laws = id => LAWS.map(([a, b, s, t]) => ({ a, b, holds: key(MODELS[id], s) === key(MODELS[id], t) }));
  return { rewire, compose, readers, describe, plug, show, words, MODELS, value, classes, laws };
})();

(() => {
  if (!window.CatsUI) return;
  const L = window.CatsLogicIII5_2, { button, mount, verdict, register } = window.CatsUI;
  const same = (a, b) => JSON.stringify(a) === JSON.stringify(b);

  register('x5_2-wire', root => {
    let m = 3, f = [2, 0];
    const V = ['a', 'b', 'c'], tup = v => `(${v.join(', ')})`, set = k => (k ? `{${Array.from({ length: k }, (_, i) => i).join(', ')}}` : '∅');
    mount(root, () => {
      const n = f.length, d = L.describe(f, m), H = 40 * Math.max(m, n, 1) + 16, y = (i, k) => H / 2 + (i - (k - 1) / 2) * 40, count = m ** n;
      const node = (x, i, k, t, anchor) => `<circle cx="${x}" cy="${y(i, k)}" r="5" fill="currentColor"/><text x="${x + (anchor === 'end' ? -14 : 14)}" y="${y(i, k) + 5}" text-anchor="${anchor}" fill="currentColor" font-size="16">${t}</text>`;
      const svg = `<svg viewBox="0 0 300 ${H}" style="max-width:20rem;width:100%" role="img" aria-label="${n ? f.map((k, i) => `output ${i} reads input ${k}`).join(', ') : 'no outputs'}">
${f.map((k, i) => `<path d="M75 ${y(k, m)} C150 ${y(k, m)} 150 ${y(i, n)} 225 ${y(i, n)}" fill="none" stroke="currentColor" stroke-width="2"/>`).join('')}
${Array.from({ length: m }, (_, i) => node(75, i, m, `${i}: ${V[i]}`, 'end')).join('')}${f.map((k, i) => node(225, i, n, `${i}: ${V[k]}`, 'start')).join('')}</svg>`;
      const some = xs => (xs.length === 1 ? `Input ${xs[0]} is` : `Inputs ${xs.slice(0, -1).join(', ')} and ${xs.at(-1)} are`);
      const note = [d.dup.length ? `${some(d.dup)} read more than once: <b>duplicated</b>.` : '', d.drop.length ? `${some(d.drop)} not read: <b>dropped</b>.` : ''].filter(Boolean).join(' ');
      return `<h4>Wire outputs to inputs</h4>
<p>Data flows from left to right. Each output reads exactly one input. Click to choose which.</p>
<div class="bar"><span>Inputs:</span>${[0, 1, 2, 3].map(k => button(k, k === m, `data-act="m:${k}" aria-label="${k} inputs"`)).join('')}</div>
<div class="bar"><span>Outputs:</span>${[0, 1, 2, 3].map(k => button(k, k === n, `data-act="n:${k}" aria-label="${k} outputs"${m === 0 && k ? ' disabled' : ''}`)).join('')}</div>
${f.map((k, i) => `<div class="bar"><span>Output ${i} reads:</span>${Array.from({ length: m }, (_, j) => button(`input ${j}`, j === k, `data-act="w:${i}:${j}" aria-label="output ${i} reads input ${j}"`)).join('')}</div>`).join('')}
<div aria-live="polite">${svg}
<div class="table"><table><tr><td>the function, from outputs to inputs</td><td>${set(n)} → ${set(m)}${n ? `: ${f.map((k, i) => `${i} ↦ ${k}`).join(', ')}` : ''}</td></tr>
<tr><td>the arrow of F<sup>op</sup>, with the data</td><td>${m} → ${n}</td></tr>
<tr><td>on values</td><td class="hot">${tup(V.slice(0, m))} ↦ ${tup(L.rewire(f, V))}</td></tr></table></div>
<p>This is <b>${d.name}</b>. ${note}${d.iso && n ? ' It can be undone.' : ''}</p>
<p>${m === 0 ? 'Without inputs there is nothing to read, so there can be no output. From 0 there is an arrow to 0 only.' : `There ${count === 1 ? 'is 1 arrow' : `are ${m}<sup>${n}</sup> = ${count} arrows`} ${m} → ${n}.`}</p></div>`;
    }, d => {
      const [a, x, z] = d.act.split(':');
      if (a === 'm') { m = +x; f = m ? f.map(k => Math.min(k, m - 1)) : []; } else if (a === 'n') f = Array.from({ length: +x }, (_, i) => f[i] ?? Math.min(i, m - 1)); else f[+x] = +z;
    });
  });

  register('x5_2-theory', root => {
    let g = [[0, 1], [2]], t = [0, 1], id = 'strings';
    const X = ['x', 'y', 'z'], U = ['u', 'v'], q = v => (typeof v === 'string' && id === 'strings' ? `“${v}”` : String(v)), tup = (v, s) => `(${v.map(s).join(', ')})`;
    const PRE = [['(x·y)·z', [[0, 1], [2]], [0, 1]], ['x·(y·z)', [[0], [1, 2]], [0, 1]], ['e·x', [[], [0]], [0, 1]], ['x twice', [[0], [0]], [0, 1]]];
    const row = (label, w, names, act) => `<div class="bar"><span>${label} = <b>${L.show(w, names)}</b></span>${names.map((c, i) => `<button data-act="${act}:${i}" aria-label="add ${c} to ${label}"${w.length > 3 ? ' disabled' : ''}>+${c}</button>`).join('')}<button data-act="${act}:del" aria-label="remove the last letter of ${label}"${w.length ? '' : ' disabled'}>⌫</button></div>`;
    mount(root, () => {
      const m = L.MODELS[id], c = L.plug(t, g), mid = g.map(w => L.value(m, w, m.v)), left = L.value(m, c, m.v), right = L.value(m, t, mid), used = [0, 1].filter(i => !t.includes(i));
      return `<h4>Two arrows of the theory of monoids</h4>
<p>First g : 3 → 2, two words in x, y, z. Then t : 2 → 1, one word in u, v. Add and remove letters.</p>
<div class="bar"><span>Examples:</span>${PRE.map(([n, a, b], i) => button(n, same(a, g) && same(b, t), `data-act="p:${i}"`)).join('')}</div>
${row('u', g[0], X, 'g0')}${row('v', g[1], X, 'g1')}${row('t', t, U, 't')}
<div class="bar"><span>Model:</span>${['strings', 'plus', 'times', 'first'].map(k => button(L.MODELS[k].name, k === id, `data-act="m:${k}"`)).join('')}</div>
<div aria-live="polite"><p>In the theory: put the two words into <b>${L.show(t, U)}</b>. The composite 3 → 1 is ${t.length ? `${t.map(i => L.show(g[i], X)).join(' · ')} = ` : ''}<b class="hot">${L.show(c, X)}</b>.</p>
<div class="table"><table><tr><th>in the model, at (x, y, z) = ${tup(m.v, q)}</th><th>result</th></tr>
<tr><td>the composite, multiplied out at once</td><td class="hot">${q(left)}</td></tr>
<tr><td>first g, which gives (u, v) = ${tup(mid, q)}, then t</td><td class="hot">${q(right)}</td></tr></table></div>
<ul class="checks"><li>${verdict(left === right, 'Both ways agree. The model respects composition, so it is a functor.')}</li></ul>
<p>${t.length === 0 ? 't is the empty word: it ignores both inputs and returns the unit.' : used.length ? `t does not use ${U[used[0]]}. So the word for ${U[used[0]]} is dropped.` : c.length === 0 ? 'Only units were put in, so the composite is the empty word.' : same(c, [0, 1, 2]) ? 'This word is reached from (x·y)·z and from x·(y·z). They are one arrow.' : 'The brackets leave no trace in the word. That is why no law has to be demanded.'}</p></div>`;
    }, d => {
      const [a, x] = d.act.split(':');
      if (a === 'm') id = x; else if (a === 'p') { g = PRE[+x][1].map(w => [...w]); t = [...PRE[+x][2]]; }
      else { const w = a === 't' ? t : g[+a[1]]; if (x === 'del') w.pop(); else if (w.length < 4) w.push(+x); }
    });
  });

  register('x5_2-collapse', root => {
    let id = 'plus', pick = [0, 1];
    const ws = L.words(2, 3), nm = w => L.show(w, ['x', 'y']);
    mount(root, () => {
      const m = L.MODELS[id], cs = L.classes(id, ws), mine = cs.find(c => c.some(w => same(w, pick))), glued = cs.filter(c => c.length > 1).length;
      return `<h4>Which words become the same function?</h4>
<p>The ${ws.length} words in x and y with at most three letters are ${ws.length} different arrows 2 → 1 of the theory. Choose a model. Words in one box are sent to the same function.</p>
<div class="bar"><span>Model:</span>${Object.entries(L.MODELS).map(([k, x]) => button(x.name, k === id, `data-act="m:${k}"`)).join('')}</div>
<div class="bar" style="align-items:stretch">${cs.map(c => `<span style="border:1px solid currentColor;border-radius:.5rem;padding:.25rem;display:inline-flex;flex-wrap:wrap;gap:.25rem">${c.map(w => button(nm(w), same(w, pick), `data-act="w:${w.join('')}"`)).join('')}</span>`).join('')}</div>
<div aria-live="polite"><p><b>${cs.length}</b> different ${cs.length === 1 ? 'function' : 'functions'}. ${m.why}</p>
<p><b>${nm(pick)}</b> ${mine.length === 1 ? 'stays apart from all other words here' : `is collapsed with ${mine.filter(w => !same(w, pick)).map(nm).join(', ')}`}.</p>
<ul class="checks">${L.laws(id).map(l => `<li>${verdict(l.holds, `${l.a} = ${l.b} ${l.holds ? 'holds' : 'does not hold'} in this model`)}</li>`).join('')}</ul>
<p>${glued ? (id === 'plus' || id === 'times' ? 'Plus and times make the same boxes. They are different models all the same: xy goes to x + y in one, and to x · y in the other.' : 'None of these equations follows from the monoid laws. They are facts about this model.') : 'Nothing is collapsed. An equation that holds here holds in every monoid.'}</p></div>`;
    }, d => { const [a, x] = d.act.split(':'); if (a === 'm') id = x; else pick = [...x].map(Number); });
  });
})();
