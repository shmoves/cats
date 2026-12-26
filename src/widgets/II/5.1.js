// Lecture II 5.1. CatsLogic5_1 is pure and tested in test/II/5.1.test.mjs; the rest draws it.
window.CatsLogic5_1 = (() => {
  /* ---------- Families between hom-functors of a small category ---------- */
  const zero = { AA: 'zA', BB: 'zB', AB: 'p', BA: 'q' };
  const ends = { zA: 'AA', zB: 'BB', p: 'AB', u: 'AB', q: 'BA', v: 'BA' };
  const twins = {};
  for (const [g, ge] of Object.entries(ends)) for (const [f, fe] of Object.entries(ends)) if (fe[1] === ge[0]) twins[`${g} ${f}`] = zero[fe[0] + ge[1]];
  const CATS = [
    { name: 'Vertex and edge', objects: ['V', 'E'], arrows: [['s', 'V', 'E'], ['t', 'V', 'E']], table: {}, start: ['E', 'E'],
      note: 'Two parallel arrows s, t from V to E. No two of them can be composed.' },
    { name: 'A pair of inverses', objects: ['A', 'B'], arrows: [['f', 'A', 'B'], ['g', 'B', 'A']], table: { 'g f': 'idA', 'f g': 'idB' }, start: ['A', 'B'],
      note: 'f from A to B and g from B to A undo each other.' },
    { name: 'The twins', objects: ['A', 'B'], arrows: Object.entries(ends).map(([n, [x, y]]) => [n, x, y]), table: twins, start: ['A', 'B'],
      note: 'Two arrows in every hom-set: idA, zA; idB, zB; p, u from A to B; q, v from B to A. Compose two arrows that are not identities, and you always get zA, zB, p or q.' },
    { name: 'Up a ladder', objects: ['A', 'B', 'C'], arrows: [['f', 'A', 'B'], ['g', 'B', 'C'], ['gf', 'A', 'C']], table: { 'g f': 'gf' }, start: ['A', 'C'],
      note: 'The order A ≤ B ≤ C. At most one arrow between two objects.' },
    { name: 'Functions Bool → Bool', objects: ['X'], arrows: [['not', 'X', 'X'], ['true', 'X', 'X'], ['false', 'X', 'X']], start: ['X', 'X'],
      table: { 'not not': 'idX', 'not true': 'false', 'not false': 'true', 'true not': 'true', 'true true': 'true', 'true false': 'true', 'false not': 'false', 'false true': 'false', 'false false': 'false' },
      note: 'One object and four arrows: a monoid. true and false stand for the constant functions.' },
  ].map(c => ({ ...c, C: window.CatsLogic.category({ ...c, objects: c.objects.map(o => [o, 0, 0]) }) }));
  const hom = (cat, x, y) => cat.C.arrows.filter(k => k.from === x && k.to === y).map(k => k.name);
  // dir 'in': the functor C(-, a). dir 'out': the functor C(a, -).
  const setAt = (cat, dir, a, x) => (dir === 'in' ? hom(cat, x, a) : hom(cat, a, x));
  const act = (cat, dir, k, h) => (dir === 'in' ? cat.C.comp(h, k) : cat.C.comp(k, h));
  // The functor turns k into a function from its value at `from` to its value at `to`.
  const moves = (cat, dir) => cat.C.arrows.filter(k => !k.identity).map(k => (dir === 'in' ? { k: k.name, from: k.to, to: k.from } : { k: k.name, from: k.from, to: k.to }));
  // A family is an object: arrow of the first functor -> arrow of the second. An arrow knows its ends, so one table is enough.
  const failures = (cat, dir, a, phi) => moves(cat, dir).flatMap(({ k, from }) => setAt(cat, dir, a, from).flatMap(h => {
    const first = phi[act(cat, dir, k, h)], last = act(cat, dir, k, phi[h]);
    return first === last ? [] : [{ k, h, moved: act(cat, dir, k, h), first, last, image: phi[h] }];
  }));
  const slots = (cat, dir, a, b) => cat.objects.flatMap(x => setAt(cat, dir, a, x).map(h => ({ x, h, options: setAt(cat, dir, b, x) })));
  function* families(cat, dir, a, b) {
    const s = slots(cat, dir, a, b);
    const go = function* (i, phi) { if (i === s.length) { yield { ...phi }; return; } for (const o of s[i].options) yield* go(i + 1, { ...phi, [s[i].h]: o }); };
    yield* go(0, {});
  }
  const bijective = (cat, dir, a, b, phi) => cat.objects.every(x => { const s = setAt(cat, dir, a, x), t = setAt(cat, dir, b, x); return s.length === t.length && new Set(s.map(h => phi[h])).size === s.length; });
  // The arrows that the embedding turns into transformations from the functor of a to the functor of b.
  const candidates = (cat, dir, a, b) => (dir === 'in' ? hom(cat, a, b) : hom(cat, b, a));
  const fromArrow = (cat, dir, a, f) => Object.fromEntries(cat.objects.flatMap(x => setAt(cat, dir, a, x).map(h => [h, dir === 'in' ? cat.C.comp(f, h) : cat.C.comp(h, f)])));
  const census = (cat, dir, a, b) => {
    let all = 0, natural = 0, bij = 0, iso = 0;
    for (const phi of families(cat, dir, a, b)) { const n = !failures(cat, dir, a, phi).length, m = bijective(cat, dir, a, b, phi); all++; natural += n; bij += m; iso += n && m; }
    return { all, natural, bij, iso, arrows: candidates(cat, dir, a, b).length };
  };

  /* ---------- Orders ---------- */
  const closure = (n, edges) => {
    const le = Array.from({ length: n }, (_, i) => Array.from({ length: n }, (_, j) => i === j));
    for (const [i, j] of edges) le[i][j] = true;
    for (let k = 0; k < n; k++) for (let i = 0; i < n; i++) for (let j = 0; j < n; j++) if (le[i][k] && le[k][j]) le[i][j] = true;
    return le;
  };
  const ORDERS = [
    { name: 'Divisors of 12', says: 'divides', items: ['1', '2', '3', '4', '6', '12'], pos: [[150, 215], [90, 150], [210, 150], [40, 85], [150, 85], [100, 25]], edges: [[0, 1], [0, 2], [1, 3], [1, 4], [2, 4], [3, 5], [4, 5]], start: [1, 4] },
    { name: '0 to 4', says: 'is at most', items: ['0', '1', '2', '3', '4'], pos: [[130, 215], [130, 168], [130, 121], [130, 74], [130, 27]], edges: [[0, 1], [1, 2], [2, 3], [3, 4]], start: [3, 1] },
    { name: 'Subsets of {x, y}', says: 'is contained in', items: ['∅', '{x}', '{y}', '{x,y}'], pos: [[130, 205], [60, 120], [200, 120], [130, 35]], edges: [[0, 1], [0, 2], [1, 3], [2, 3]], start: [1, 2] },
    { name: 'Links between pages', says: 'leads to', items: ['Home', 'News', 'Blog', 'Legal'], pos: [[55, 195], [55, 90], [205, 195], [140, 25]], edges: [[0, 1], [1, 0], [1, 3], [2, 3]], start: [0, 1] },
  ].map(o => ({ ...o, le: closure(o.items.length, o.edges) }));
  // dir 'in': everything below a. dir 'out': everything above a.
  const side = (o, dir, a) => o.items.map((_, x) => (dir === 'in' ? o.le[x][a] : o.le[a][x]));
  const compare = (o, dir, a, b) => {
    const s = side(o, dir, a), t = side(o, dir, b);
    const blocked = s.flatMap((v, x) => (v && !t[x] ? [x] : []));
    const both = s.map((v, x) => v && t[x]);
    return { s, t, blocked, exists: !blocked.length, both, represents: o.items.flatMap((_, c) => (side(o, dir, c).every((v, x) => v === both[x]) ? [c] : [])) };
  };
  return { CATS, hom, setAt, act, moves, failures, slots, families, bijective, candidates, fromArrow, census, ORDERS, side, compare };
})();

(() => {
  if (!window.CatsUI) return;
  const L = window.CatsLogic5_1, { list, verdict, button, mount, register } = window.CatsUI;
  const show = n => n.replace(/^id(.)$/, 'id<sub>$1</sub>').replace(/^z(.)$/, 'z<sub>$1</sub>').replace(/^gf$/, 'g∘f');
  const plain = n => n.replace(/^gf$/, 'g∘f');

  register('x5_1-families', root => {
    let n, dir = 'in', a, b, phi, count;
    const cat = () => L.CATS[n];
    const reset = () => { phi = Object.fromEntries(L.slots(cat(), dir, a, b).map(s => [s.h, s.options[0]])); count = false; };
    const load = k => { n = k; [a, b] = cat().start; reset(); };
    load(0);
    // Start with the edge kept and its two ends exchanged, as in the text.
    phi = { ...phi, s: 't', t: 's' };
    mount(root, () => {
      const c = cat(), F = o => (dir === 'in' ? `C(–, ${o})` : `C(${o}, –)`), S = (o, x) => (dir === 'in' ? `C(${x}, ${o})` : `C(${o}, ${x})`), slots = L.slots(c, dir, a, b);
      const none = slots.some(s => !s.options.length), arrows = L.candidates(c, dir, a, b), way = dir === 'in' ? `${a} → ${b}` : `${b} → ${a}`;
      const at = x => {
        const from = L.setAt(c, dir, a, x), to = L.setAt(c, dir, b, x);
        const body = !from.length ? `<p>${S(a, x)} is empty. There is exactly one function out of it, and nothing to choose.</p>`
          : !to.length ? `<p><span class="no">✗</span> ${S(a, x)} has ${from.length === 1 ? 'an element' : 'elements'} (${list(from.map(show))}), and ${S(b, x)} is empty. There is no function here.</p>`
          : `<div class="table"><table class="grid-table"><tr><th></th>${to.map(t => `<th scope="col">${show(t)}</th>`).join('')}</tr>${from.map(h => `<tr><th scope="row">${show(h)}</th>${to.map(t => `<td>${button(phi[h] === t ? '●' : '', phi[h] === t, `data-cell="${h},${t}" aria-label="${plain(h)} goes to ${plain(t)}"`)}</td>`).join('')}</tr>`).join('')}</table></div>`;
        return `<div><b>at ${x}: ${S(a, x)} → ${S(b, x)}</b>${body}</div>`;
      };
      let out;
      if (none) out = `<li>${verdict(false, `<b>No family at all</b>, so no natural transformation. And indeed there is no arrow ${way}.`)}</li>`;
      else {
        const bad = L.failures(c, dir, a, phi), id = `id${a}`, f = phi[id], eq = dir === 'in' ? h => `${show(f)} ∘ ${show(h)}` : h => `${show(h)} ∘ ${show(f)}`, bij = L.bijective(c, dir, a, b, phi);
        if (bad.length) {
          const q = bad[0], comp = (h, k) => (dir === 'in' ? `${show(h)} ∘ ${show(k)}` : `${show(k)} ∘ ${show(h)}`);
          out = `<li>${verdict(false, `<b>Not natural.</b> Take ${show(q.h)} and compose it with ${show(q.k)}. First compose, then α: ${comp(q.h, q.k)} = ${show(q.moved)}, which α sends to ${show(q.first)}. First α, then compose: α gives ${show(q.image)}, and ${comp(q.image, q.k)} = ${show(q.last)}.${bad.length > 1 ? ` (${bad.length} such checks fail.)` : ''}`)}</li>
<li>So this family is not in the functor category, and no arrow ${way} stands behind it. <b>Repair it</b> keeps what α does to ${show(id)} and lets the lemma fill in the rest.</li>${bij ? '<li>Every component is one-to-one and onto. That is not enough.</li>' : ''}`;
        } else out = `<li>${verdict(true, `<b>Natural.</b> α sends ${show(id)} to ${show(f)}. So α must be “compose with ${show(f)}”, and it is: ${slots.map(s => `${eq(s.h)} = ${show(phi[s.h])}`).join(', ')}.`)}</li>
<li>The arrow behind α is ${show(f)} : ${way}. ${a === b ? '' : dir === 'in' ? 'It points the same way as α.' : 'It points the opposite way to α.'}</li>
<li>${bij ? verdict(true, `Every component is one-to-one and onto, so α is a natural isomorphism${a === b ? '' : `, and ${a} ≅ ${b}`}. The arrow ${show(f)} is an isomorphism.`) : `Some component is not one-to-one or not onto, so α is not an isomorphism, and neither is ${show(f)}.`}</li>`;
      }
      const k = count ? L.census(c, dir, a, b) : null;
      return `<h4>Every family, and those that come from an arrow</h4>
<p>α gives, for each object x, a function between two hom-sets. Click a cell to change it.</p>
<div class="bar"><b>Category:</b> ${L.CATS.map((q, i) => button(q.name, i === n, `data-act="load:${i}"`)).join('')}</div>
<p>${c.note.replace(/\b(id|z)([ABXVE])\b/g, '$1<sub>$2</sub>')}</p>
<div class="bar"><b>Compare:</b> ${button('arrows in, C(–, a)', dir === 'in', 'data-act="dir:in"')}${button('arrows out, C(a, –)', dir === 'out', 'data-act="dir:out"')}</div>
<div class="bar"><b>a:</b> ${c.objects.map(o => button(o, o === a, `data-act="a:${o}" aria-label="a is ${o}"`)).join('')} <b>b:</b> ${c.objects.map(o => button(o, o === b, `data-act="b:${o}" aria-label="b is ${o}"`)).join('')}</div>
<p><b>α : ${F(a)} ⇒ ${F(b)}</b></p>
<div class="cols" style="grid-template-columns:repeat(auto-fit,minmax(min(100%,13rem),1fr))">${c.objects.map(at).join('')}</div>
<div class="bar">${none ? '' : button('Repair it', null, 'data-act="repair"')}${arrows.map(f => button(`Use ${plain(f)}`, null, `data-act="use:${f}"`)).join('')}${button(count ? 'Hide the count' : 'Count them all', null, 'data-act="count"')}</div>
<ul class="checks" aria-live="polite">${out}${k ? `<li><b>${k.all} famil${k.all === 1 ? 'y' : 'ies'}, ${k.natural} of them natural. Arrows ${way}: ${k.arrows}.</b> The last two numbers always agree. ${k.bij} famil${k.bij === 1 ? 'y is' : 'ies are'} one-to-one and onto everywhere, and ${k.iso} of those ${k.iso === 1 ? 'is' : 'are'} natural.</li>` : ''}</ul>`;
    }, d => {
      if (d.cell) { const [h, t] = d.cell.split(','); phi[h] = t; return; }
      if (d.act === 'count') return void (count = !count);
      if (d.act === 'repair') return void (phi = L.fromArrow(cat(), dir, a, phi[`id${a}`]));
      if (!d.act) return false;
      const [w, v] = d.act.split(':');
      if (w === 'load') return load(+v);
      if (w === 'use') return void (phi = L.fromArrow(cat(), dir, a, v));
      if (w === 'dir') dir = v; else if (w === 'a') a = v; else if (w === 'b') b = v; else return false;
      reset();
    });
  });

  register('x5_1-below', root => {
    let n, dir = 'in', a, b;
    const load = k => { n = k; [a, b] = L.ORDERS[k].start; };
    load(0);
    mount(root, () => {
      const o = L.ORDERS[n], r = L.compare(o, dir, a, b), name = i => o.items[i], A = name(a), B = name(b);
      const sign = dir === 'in' ? '↓' : '↑', set = v => { const m = v.flatMap((q, x) => (q ? [name(x)] : [])); return m.length ? `{ ${m.join(', ')} }` : '∅'; };
      const wide = i => Math.max(17, name(i).length * 5 + 9);
      let svg = '';
      for (const [i, j] of o.edges) {
        const [p, q] = [o.pos[i], o.pos[j]], dx = q[0] - p[0], dy = q[1] - p[1], l = Math.hypot(dx, dy), two = o.edges.some(e => e[0] === j && e[1] === i) ? 7 : 0, ox = -dy / l * two, oy = dx / l * two;
        const cut = (m, g) => Math.min(Math.abs(dx) > 1e-9 ? (wide(m) + g) / Math.abs(dx / l) : 1e9, Math.abs(dy) > 1e-9 ? (15 + g) / Math.abs(dy / l) : 1e9);
        svg += `<g class="map"><path d="M${(p[0] + ox + dx / l * cut(i, 2)).toFixed(1)},${(p[1] + oy + dy / l * cut(i, 2)).toFixed(1)} L${(q[0] + ox - dx / l * cut(j, 4)).toFixed(1)},${(q[1] + oy - dy / l * cut(j, 4)).toFixed(1)}" marker-end="url(#mh)"/></g>`;
      }
      o.items.forEach((t, x) => {
        const [cx, cy] = o.pos[x], s = r.s[x], u = r.t[x];
        const fill = s && !u ? 'var(--set-bg)' : u ? 'var(--cat-bg)' : 'var(--panel)', stroke = s && !u ? 'var(--set)' : u ? 'var(--cat)' : 'var(--line)';
        svg += `<rect x="${cx - wide(x)}" y="${cy - 15}" width="${2 * wide(x)}" height="30" rx="15" style="fill:${fill};stroke:${stroke};stroke-width:${s ? 3 : 1.5}${s && u ? '' : s ? '' : u ? ';stroke-dasharray:4 3' : ''}"/><text x="${cx}" y="${cy + 5}" text-anchor="middle" style="font:13px var(--sans);fill:var(--ink)">${t}</text>`;
      });
      const pic = `<svg viewBox="0 0 270 240" style="max-width:300px;margin:auto" role="img" aria-label="${o.name}. ${sign}${A} is ${set(r.s)}, ${sign}${B} is ${set(r.t)}."><defs><marker id="mh" viewBox="0 0 10 10" refX="8" refY="5" markerWidth="8" markerHeight="8" markerUnits="userSpaceOnUse" orient="auto"><path d="M1,1 L9,5 L1,9" fill="none" stroke="context-stroke" stroke-width="1.5"/></marker></defs>${svg}</svg>`;
      const H = (x, y) => (dir === 'in' ? `C(${x}, ${y})` : `C(${y}, ${x})`), v = q => (q ? '{•}' : '∅');
      const kind = (s, u) => (s && !u ? '<span class="no">✗ none: • has nowhere to go</span>' : s ? '<span class="ok">✓</span> the identity' : u ? '<span class="ok">✓</span> the empty function' : '<span class="ok">✓</span> the identity of ∅');
      const claim = dir === 'in' ? [A, B] : [B, A], holds = dir === 'in' ? o.le[a][b] : o.le[b][a];
      const w = r.represents.map(name);
      return `<h4>From elements to ${dir === 'in' ? 'down-sets' : 'up-sets'}</h4>
<p>Choose an order and two of its elements. The functor of an element becomes a set: ${dir === 'in' ? 'everything below it' : 'everything above it'}, itself included.</p>
<div class="bar"><b>Order:</b> ${L.ORDERS.map((q, i) => button(q.name, i === n, `data-act="load:${i}"`)).join('')}</div>
<div class="bar"><b>Take:</b> ${button('arrows in, ↓a = C(–, a)', dir === 'in', 'data-act="dir:in"')}${button('arrows out, ↑a = C(a, –)', dir === 'out', 'data-act="dir:out"')}</div>
<div class="bar"><b>a:</b> ${o.items.map((t, i) => button(t, i === a, `data-act="a:${i}" aria-label="a is ${t}"`)).join('')}</div>
<div class="bar"><b>b:</b> ${o.items.map((t, i) => button(t, i === b, `data-act="b:${i}" aria-label="b is ${t}"`)).join('')}</div>
<div class="cols"><div>${pic}<p>Thick outline: in ${sign}${A}. Blue: in ${sign}${B}. Orange: in ${sign}${A} but not in ${sign}${B}.</p></div>
<div class="table"><table><tr><th>x</th><th>${H('x', A)}</th><th>${H('x', B)}</th><th>function</th></tr>${o.items.map((t, x) => `<tr><td>${t}</td><td>${v(r.s[x])}</td><td>${v(r.t[x])}</td><td>${kind(r.s[x], r.t[x])}</td></tr>`).join('')}</table></div></div>
<ul class="checks" aria-live="polite"><li>${verdict(r.exists, r.exists ? `<b>A natural transformation ${sign}${A} ⇒ ${sign}${B} exists</b>: ${sign}${A} = ${set(r.s)} is contained in ${sign}${B} = ${set(r.t)}.` : `<b>No natural transformation ${sign}${A} ⇒ ${sign}${B}.</b> ${list(r.blocked.map(name))} ${r.blocked.length === 1 ? 'is' : 'are'} in ${sign}${A} and not in ${sign}${B}.`)}</li>
<li>${verdict(holds, `${claim[0]} ${o.says} ${claim[1]}: ${holds ? 'yes' : 'no'}. The two lines always agree.${dir === 'out' ? ' Note that a and b have changed places.' : ''}`)}</li>
${a !== b && r.exists && L.compare(o, dir, b, a).exists ? `<li>The sets are equal, although ${A} and ${B} are different elements. Each ${o.says} the other, so they are isomorphic. The embedding cannot tell them apart.</li>` : ''}
<li>${sign}${A} ∩ ${sign}${B} = ${set(r.both)}. ${w.length ? `This is ${sign}${w.join(` = ${sign}`)}, so ${w.join(' (or ')}${w.length > 1 ? ')' : ''} is the ${dir === 'in' ? 'product (the largest common lower bound)' : 'coproduct (the smallest common upper bound)'} of ${A} and ${B}.` : `No element has exactly this ${dir === 'in' ? 'down-set' : 'up-set'}, so ${A} and ${B} have no ${dir === 'in' ? 'product' : 'coproduct'} in this order.`}</li></ul>`;
    }, d => {
      if (!d.act) return false;
      const [w, v] = d.act.split(':');
      if (w === 'load') return load(+v);
      if (w === 'dir') dir = v; else if (w === 'a') a = +v; else if (w === 'b') b = +v; else return false;
    });
  });
})();
