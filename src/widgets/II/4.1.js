// Lecture II 4.1. CatsLogic4_1 is pure and tested in test/II/4.1.test.mjs; the rest draws it.
window.CatsLogic4_1 = (() => {
  /* ---------- The hom-functor of a small category ---------- */
  const obj = (...names) => names.map(n => [n]);
  const HOMS = {
    'Two ways into x': { a: 'a', f: 'f', objects: obj('a', 'x', 'y'), arrows: [['p', 'a', 'x'], ['q', 'a', 'x'], ['f', 'x', 'y'], ['fp', 'a', 'y'], ['fq', 'a', 'y'], ['r', 'a', 'y']], table: { 'f p': 'fp', 'f q': 'fq' } },
    'f glues them together': { a: 'a', f: 'f', objects: obj('a', 'x', 'y'), arrows: [['p', 'a', 'x'], ['q', 'a', 'x'], ['f', 'x', 'y'], ['k', 'a', 'y']], table: { 'f p': 'k', 'f q': 'k' } },
    'The order 1 ≤ 2 ≤ 3': { a: '2', f: '1≤2', objects: obj('1', '2', '3'), arrows: [['1≤2', '1', '2'], ['2≤3', '2', '3'], ['1≤3', '1', '3']], table: { '2≤3 1≤2': '1≤3' } },
    'The button': { a: '•', f: 's', objects: obj('•'), arrows: [['s', '•', '•']], table: { 's s': 'id•' } },
    'Adding modulo 3': { a: '•', f: '+1', objects: obj('•'), arrows: [['+1', '•', '•'], ['+2', '•', '•']], table: { '+1 +1': '+2', '+1 +2': 'id•', '+2 +1': 'id•', '+2 +2': '+1' } },
  };
  const cat = name => window.CatsLogic.category(HOMS[name]);
  const hom = (name, a, x) => cat(name).arrows.filter(u => u.from === a && u.to === x).map(u => u.name);
  // C(a, f) as a list of pairs [u, f after u], with what it glues and what it misses.
  const homMap = (name, a, f) => {
    const c = cat(name), { from, to } = c.get(f), source = hom(name, a, from), target = hom(name, a, to), pairs = source.map(u => [u, c.comp(f, u)]);
    return { from, to, source, target, pairs, glued: target.filter(v => pairs.filter(p => p[1] === v).length > 1), missed: target.filter(v => !pairs.some(p => p[1] === v)) };
  };

  /* ---------- Streams: looking something up ---------- */

  const RULES = { square: { name: 'n²', at: n => String(n * n) }, letter: { name: 'the n-th letter', at: n => `“${String.fromCharCode(97 + n)}”` }, parity: { name: 'even or odd', at: n => (n % 2 ? 'odd' : 'even') } };
  // One row per call of index: the key that is left, how far the function has been shifted, and the head there.
  const walk = (rule, key, max = 4) => {
    const rows = [];
    for (let k = key, shift = 0; rows.length < (key < 0 ? max : key + 1); k--, shift++) rows.push({ key: k, shift, head: RULES[rule].at(shift) });
    return { rows, ends: key >= 0, answer: key >= 0 ? rows[key].head : null };
  };

  /* ---------- Cost of asking ---------- */

  const costs = (size, asked) => ({ direct: asked.length, table: size, lazy: new Set(asked).size });

  /* ---------- Logarithms by counting ---------- */

  const INF = '∞';
  const choose2 = n => n * (n - 1) / 2;
  // count(n) = number of values of F(A) when A has n elements. log: the number of keys, or null if there is none.
  const FUNCTORS = {
    'A': { count: n => n, log: 1, why: 'A table with one place is the same as its content. The key type is Unit.' },
    'A × A': { count: n => n * n, log: 2, why: 'The keys are “first” and “second”.' },
    '(A × A) × (A × A)': { count: n => n ** 4, log: 4, why: 'To name a place you say which pair, and which part of it: 2 · 2 = 4 keys.' },
    'Unit': { count: () => 1, log: 0, why: 'A table without places. There is one, whatever A is. The key type is Empty. The column n = 0 shows that no other number of keys will do.' },
    'Option A': { count: n => 1 + n, log: null, why: 'There are two shapes, <code>none</code> and <code>some</code>. A table has only one shape, and the column n = 1 sees it.' },
    'Bool × A': { count: n => 2 * n, log: null, why: 'The boolean is stored next to the A and does not depend on a key. The column n = 1 sees it.' },
    'List A': { count: n => (n ? INF : 1), log: null, why: 'Every length is a shape of its own. So for n = 1 there are infinitely many lists.' },
    'unordered pairs': { count: n => choose2(n) + n, log: null, why: 'With one element there is only one unordered pair, so the column n = 1 notices nothing. The column n = 2 does: 3 is not a power of 2. Without an order the two places have no names, so there is nothing that could serve as a key.' },
    'does A have an element?': { count: n => (n ? 1 : 0), log: null, why: 'For n ≥ 1 it looks like the functor Unit, with 0 keys. The column n = 0 tells them apart: a table without places exists even if A is empty.' },
    'Stream A': { count: n => (n < 2 ? n : INF), log: INF, why: 'The keys are the natural numbers. For n ≥ 2 both sides are infinite. Counting cannot say more than that, and the proof is the pair tabulate and index.' },
  };
  // How many functions there are from L keys to n values.
  const power = (n, L) => (L === INF ? (n < 2 ? n : INF) : n ** L);
  const SIZES = [0, 1, 2, 3, 4], KEYS = [0, 1, 2, 3, 4, INF];
  const compare = (F, L) => SIZES.map(n => ({ n, have: FUNCTORS[F].count(n), need: power(n, L) })).map(r => ({ ...r, ok: r.have === r.need }));
  const possible = F => KEYS.filter(L => compare(F, L).every(r => r.ok));

  return { HOMS, cat, hom, homMap, RULES, walk, costs, INF, FUNCTORS, SIZES, KEYS, power, compare, possible };
})();

(() => {
  if (!window.CatsUI) return;
  const L = window.CatsLogic4_1, { list, verdict, button, drawSets, mount, register } = window.CatsUI;
  const set = xs => (xs.length ? `{${xs.join(', ')}}` : '∅');

  register('x4_1-hom', root => {
    let name, a, f, u;
    const load = n => { name = n; ({ a, f } = L.HOMS[n]); u = 0; };
    load('Two ways into x');
    const show = n => (n.startsWith('id') ? 'id' : n);
    mount(root, () => {
      const c = L.cat(name), m = L.homMap(name, a, f), one = c.arrows.filter(r => r.identity).length === 1;
      if (u >= m.source.length) u = 0;
      const pic = drawSets([{ name: `C(${a}, ${m.from})`, items: m.source.map(show) }, { name: `C(${a}, ${m.to})`, items: m.target.map(show) }],
        m.pairs.map(([, v], i) => ({ from: [0, i], to: [1, m.target.indexOf(v)], cls: i === u ? 'hot' : 'b' })), k => k === 0, m.source.length ? [0, u] : null, m.missed.map(v => [1, m.target.indexOf(v)]));
      const [p, v] = m.pairs[u] ?? [], notes = [];
      if (!m.source.length) notes.push(`There is no arrow from ${a} to ${m.from}, so C(${a}, ${m.from}) is empty and there is nothing to carry over. C(${a}, f) is the only function out of the empty set.`);
      else notes.push(`The chosen arrow is u = ${show(p)}, from ${a} to ${m.from}. Composing with ${show(f)} after it gives ${show(f)} ∘ ${show(p)} = <b>${show(v)}</b>, from ${a} to ${m.to}.`);
      if (c.get(f).identity) notes.push('This f is an identity, so nothing moves. That is the first functor law, and it holds because of the identity law of the category.');
      else {
        if (m.glued.length) notes.push(`Seen from ${m.to}, ${list(m.source.filter(s => m.glued.includes(m.pairs.find(q => q[0] === s)[1])).map(show))} can no longer be told apart: they are glued together.`);
        if (m.missed.length) notes.push(`${list(m.missed.map(show))} (dashed) ${m.missed.length > 1 ? 'are arrows' : 'is an arrow'} from ${a} to ${m.to} that ${m.missed.length > 1 ? 'do' : 'does'} not come through f.`);
        if (m.source.length && !m.glued.length && !m.missed.length) notes.push(`Every arrow on the right is hit exactly once.${one ? ' The set that belongs to the only object is the set of all arrows, and an arrow acts on it by composition.' : ''}`);
      }
      if (m.from === a && !c.get(f).identity) notes.push(`Notice where id goes: id ↦ ${show(f)} ∘ id = ${show(f)}. The identity is sent to f itself.`);
      return `<h4>The arrows out of a, seen from two places</h4>
<p>Choose an object a and an arrow f. On the left are the arrows from a to the source of f, on the right those from a to its target. Click one on the left to follow it.</p>
<div class="bar">${Object.keys(L.HOMS).map(n => button(n, n === name, `data-act="load:${n}"`)).join('')}</div>
<p>Objects: ${list(L.HOMS[name].objects.map(o => o[0]))}. Arrows besides the identities: ${list(L.HOMS[name].arrows.map(([n, s, t]) => `${n} : ${s} → ${t}`))}.</p>
<div class="bar"><b>a</b> ${L.HOMS[name].objects.map(([o]) => button(o, o === a, `data-act="a:${o}"`)).join('')}</div>
<div class="bar"><b>f</b> ${c.arrows.map(r => button(r.identity ? `id on ${r.from}` : r.name, r.name === f, `data-act="f:${r.name}"`)).join('')}</div>
${pic}
<p>C(${a}, ${m.from}) = ${set(m.source.map(show))}, C(${a}, ${m.to}) = ${set(m.target.map(show))}</p>
<ul class="checks" aria-live="polite">${notes.map(t => `<li>${t}</li>`).join('')}</ul>`;
    }, d => {
      if (d.dot) { const [k, i] = d.dot.split(',').map(Number); if (k) return false; u = i; return; }
      const [k, v] = (d.act ?? '').split(/:(.*)/);
      if (k === 'load') load(v); else if (k === 'a') { a = v; u = 0; } else if (k === 'f') { f = v; u = 0; } else return false;
    });
  });

  register('x4_1-stream', root => {
    let rule = 'square', key = 3;
    const call = (s, k) => `index s<sub>${s}</sub> ${k < 0 ? `(${k})`.replace('-', '−') : k}`;
    mount(root, () => {
      const w = L.walk(rule, key), R = L.RULES[rule];
      const rows = w.rows.map(r => `<tr><td><code>${call(r.shift, r.key)}</code></td><td><code>tabulate (n ↦ f ${r.shift ? `(n + ${r.shift})` : 'n'})</code></td><td>f ${r.shift} = ${r.head}</td><td>${r.key === 0 ? `<span class="ok">the key is 0: answer ${r.head}</span>` : 'not 0: go to the tail, key − 1'}</td></tr>`).join('');
      return `<h4>Looking up a key in tabulate f</h4>
<p>s<sub>0</sub> is <code>tabulate f</code>, s<sub>1</sub> is its tail, s<sub>2</sub> the tail of that, and so on.</p>
<div class="bar"><b>f n</b> ${Object.entries(L.RULES).map(([k, r]) => button(r.name, k === rule, `data-act="rule:${k}"`)).join('')}</div>
<div class="bar"><b>key</b> ${[-2, -1, 0, 1, 2, 3, 4, 5].map(k => button(String(k).replace('-', '−'), k === key, `data-act="key:${k}"`)).join('')}</div>
<div class="table"><table><tr><th>Call</th><th>The stream</th><th>Its head</th><th>Decision</th></tr>${rows}${w.ends ? '' : '<tr><td>⋮</td><td>⋮</td><td>⋮</td><td>⋮</td></tr>'}</table></div>
<div aria-live="polite">${w.ends
    ? `<p>${verdict(true, `The answer is ${w.answer}, and that is f ${key}.`)} ${key ? `The key went down ${key} time${key > 1 ? 's' : ''}, and the function was shifted ${key} time${key > 1 ? 's' : ''}. The two cancel. The walk took ${key + 1} calls, so a stream is a slow table for large keys.` : 'No step was needed: the head is f 0.'}</p>`
    : `<p>${verdict(false, 'This never ends.')} The key moves away from 0. Every entry of the stream is f at 0, 1, 2, …, so f (${String(key).replace('-', '−')}) was never stored. This is why the keys must be natural numbers and not integers.</p>`}</div>`;
    }, d => {
      const [k, v] = (d.act ?? '').split(':');
      if (k === 'rule') rule = v; else if (k === 'key') key = +v; else return false;
    });
  });

  register('x4_1-memo', root => {
    let size = 6, asked = [0, 3, 3];
    const MAX = 30;
    mount(root, () => {
      const c = L.costs(size, asked), full = asked.length >= MAX, best = Math.min(c.direct, c.table), seen = new Set(asked);
      const bar = (label, n, note) => `<tr><th scope="row">${label}</th><td><b>${n}</b></td><td style="width:45%"><div style="height:.8rem;border-radius:4px;background:var(--cat);width:${(100 * n) / MAX}%"></div></td><td>${note}</td></tr>`;
      const verdictText = !asked.length ? `Nobody has asked anything yet. The full table has already cost ${size} evaluations, and the other two methods nothing.`
        : c.direct < c.table ? `With ${asked.length} question${asked.length > 1 ? 's' : ''} for ${size} keys, computing each time is still cheaper than the full table.`
          : c.direct === c.table ? 'Break-even: as many questions as keys. From the next question on, the full table is ahead of computing each time.'
            : `The table has paid off: ${c.direct - c.table} evaluation${c.direct - c.table > 1 ? 's' : ''} saved, and every further question is free.`;
      return `<h4>How often is f evaluated?</h4>
<p>f is slow, and it has ${size} possible arguments. Click a key to ask for f of it.</p>
<div class="bar"><b>Keys</b> ${[4, 6, 10].map(n => button(n, n === size, `data-act="size:${n}"`)).join('')}</div>
<div class="bar"><b>Ask for</b> ${Array.from({ length: size }, (_, k) => button(`f ${k}`, null, `data-act="ask:${k}"${full ? ' disabled' : ''}`)).join('')}</div>
<div class="bar">${button('The same key five times', null, `data-act="same"${full ? ' disabled' : ''}`)}${button('Every key once', null, `data-act="all"${full ? ' disabled' : ''}`)}${button('Start again', null, 'data-act="clear"')}</div>
<p>Questions so far: ${asked.length ? asked.map(k => `f ${k}`).join(', ') : 'none'}.${full ? ' That is enough. Start again for more.' : ''}</p>
<div class="table"><table><tr><th>Method</th><th>Evaluations</th><td></td><th>Counts</th></tr>
${bar('Compute each time', c.direct, 'questions')}${bar('Full table first', c.table, 'keys')}${bar('Fill the table on demand', c.lazy, 'different questions')}</table></div>
<p>Table filled on demand: ${Array.from({ length: size }, (_, k) => (seen.has(k) ? `<b class="ok">f ${k}</b>` : `<span style="color:var(--soft)">f ${k}?</span>`)).join(' · ')}</p>
<p aria-live="polite">${verdictText} Filling on demand is never worse than either: ${c.lazy} ≤ ${best}. (Its price is not shown here: every question must first check whether the entry is there.)</p>`;
    }, d => {
      const [k, v] = (d.act ?? '').split(':'), add = ks => { asked = [...asked, ...ks].slice(0, MAX); };
      if (k === 'size') { size = +v; asked = asked.filter(q => q < size); }
      else if (k === 'ask') add([+v]);
      else if (k === 'same') add(Array(5).fill(asked.at(-1) ?? 0));
      else if (k === 'all') add(Array.from({ length: size }, (_, q) => q));
      else if (k === 'clear') asked = [];
      else return false;
    });
  });

  register('x4_1-log', root => {
    let F = 'A × A', K = 1;
    const keys = k => (k === L.INF ? 'as many keys as natural numbers' : `${k} key${k === 1 ? '' : 's'}`), num = x => (x === L.INF ? '∞' : x);
    mount(root, () => {
      const rows = L.compare(F, K), bad = rows.filter(r => !r.ok), fits = L.possible(F), { log, why } = L.FUNCTORS[F];
      const others = L.KEYS.map(k => [k, L.compare(F, k).find(r => !r.ok)]);
      const end = !bad.length
        ? `<p>${verdict(true, `<b>All columns agree with ${keys(K)}.</b>`)} Counting allows it, and here there really is a representation. ${why}</p>`
        : fits.length ? `<p>${verdict(false, `<b>${keys(K)}: no.</b>`)} The first column that disagrees is n = ${bad[0].n}. Try another number of keys.</p>`
          : `<p>${verdict(false, `<b>${keys(K)}: no.</b>`)} The first column that disagrees is n = ${bad[0].n}. And no other number works either: ${others.map(([k, r]) => `${num(k)} fails at n = ${r.n}`).join(', ')}. So this functor has no logarithm. ${why}</p>`;
      return `<h4>Is there a logarithm?</h4>
<p>Choose a functor F, and guess how many keys it has. If F(A) ≅ (R → A) and R has r elements, then for an A with n elements there must be n<sup>r</sup> values.</p>
<div class="bar"><b>F(A)</b> ${Object.keys(L.FUNCTORS).map(k => button(k, k === F, `data-act="F:${k}"`)).join('')}</div>
<div class="bar"><b>r</b> ${L.KEYS.map(k => button(num(k), k === K, `data-act="K:${k}" aria-label="${keys(k)}"`)).join('')}</div>
<div class="table"><table><tr><th>elements of A, n</th>${rows.map(r => `<th>${r.n}</th>`).join('')}</tr>
<tr><th scope="row">values of F(A)</th>${rows.map(r => `<td>${num(r.have)}</td>`).join('')}</tr>
<tr><th scope="row">n<sup>${num(K)}</sup></th>${rows.map(r => `<td class="${r.ok ? '' : 'clash'}">${num(r.need)}</td>`).join('')}</tr></table></div>
<div aria-live="polite">${end}</div>`;
    }, d => {
      const [k, v] = (d.act ?? '').split(/:(.*)/);
      if (k === 'F') F = v; else if (k === 'K') K = v === L.INF ? v : +v; else return false;
    });
  });
})();
