// Interactive parts of chapter 1.2. CatsLogic1_2 is pure and tested in test/1.2.test.mjs.
window.CatsLogic1_2 = (() => {
  /* ---- Composition tables that may be wrong ----
     arrows: [name, from, to]; table: { 'g f': name or '' }. Unlike CatsLogic.category, nothing is
     assumed about identities: they are looked for in the table. */
  const composable = (arrows, g, f) => arrows.find(a => a[0] === f)[2] === arrows.find(a => a[0] === g)[1];
  const pairs = arrows => arrows.flatMap(g => arrows.filter(f => f[2] === g[1]).map(f => [g[0], f[0]]));
  const check = ({ objects, arrows, table }) => {
    const get = n => arrows.find(a => a[0] === n), at = (g, f) => table[`${g} ${f}`] || null;
    const blank = [], wrongEnds = [];
    for (const [g, f] of pairs(arrows)) {
      const r = at(g, f);
      if (!r) blank.push([g, f]);
      else if (get(r)[1] !== get(f)[1] || get(r)[2] !== get(g)[2]) wrongEnds.push([g, f, r]);
    }
    const identities = objects.map(([o]) => {
      const loops = arrows.filter(a => a[1] === o && a[2] === o).map(a => a[0]);
      const tried = loops.map(e => {
        const fails = [
          ...arrows.filter(a => a[2] === o && at(e, a[0]) !== a[0]).map(a => [e, a[0], a[0]]),
          ...arrows.filter(a => a[1] === o && at(a[0], e) !== a[0]).map(a => [a[0], e, a[0]])];
        return { e, fails: fails.map(([g, f, want]) => ({ g, f, want, got: at(g, f) })) };
      });
      return { o, id: tried.find(t => !t.fails.length)?.e ?? null, tried };
    });
    const assoc = []; let triples = 0, skipped = 0;
    for (const [g, f] of pairs(arrows)) for (const h of arrows) {
      if (h[1] !== get(g)[2]) continue;
      triples++;
      const hg = at(h[0], g), gf = at(g, f);
      const okEnds = (r, x, y) => r && composable(arrows, x, y);
      const left = okEnds(hg, hg ?? g, f) ? at(hg, f) : null, right = okEnds(gf, h[0], gf ?? g) ? at(h[0], gf) : null;
      if (!left || !right) skipped++;
      else if (left !== right) assoc.push({ h: h[0], g, f, hg, gf, left, right });
    }
    return { blank, wrongEnds, identities, assoc, triples, skipped,
      isCategory: !blank.length && !wrongEnds.length && identities.every(i => i.id) && !assoc.length };
  };
  // Every way to fill the open cells with well-typed entries, keeping those that satisfy the laws.
  const solutions = ({ objects, arrows, table, open }) => {
    const out = [];
    const go = (i, t) => {
      if (i === open.length) { if (check({ objects, arrows, table: t }).isCategory) out.push(t); return; }
      for (const a of arrows) go(i + 1, { ...t, [open[i]]: a[0] });
    };
    go(0, table);
    return out;
  };

  const withIds = (arrows, ids, rest) => {
    const table = { ...rest };
    for (const [e, , o] of arrows.filter(a => ids.includes(a[0]))) for (const [n, from, to] of arrows) {
      if (to === o) table[`${e} ${n}`] = n;
      if (from === o) table[`${n} ${e}`] = n;
    }
    return table;
  };
  const make = p => ({ ...p, table: withIds(p.arrows, p.ids, p.start), open: Object.keys(p.start) });
  const PUZZLES = [
    { name: '1. A missing composite', objects: [['A', 0, 0], ['B', 1.5, 0], ['C', 3, 0]], ids: ['idA', 'idB', 'idC'],
      arrows: [['idA', 'A', 'A'], ['idB', 'B', 'B'], ['idC', 'C', 'C'], ['f', 'A', 'B'], ['g', 'B', 'C']], start: { 'g f': '' },
      extra: [['h', 'A', 'C'], ['k', 'A', 'C']],
      task: 'f ends where g starts, so there must be a composite g ∘ f. Which of the arrows you have could it be? If none can, add one.',
      done: 'The blank is filled by an arrow A → C. With two arrows A → C you could choose either one, and each choice gives a category. That they are parallel does not make both of them the composite.' },
    { name: '2. Who is the identity?', objects: [['X', 1, 0]], ids: [], arrows: [['p', 'X', 'X'], ['q', 'X', 'X']],
      start: { 'p p': 'p', 'p q': 'p', 'q p': 'q', 'q q': 'q' },
      task: 'Every composite exists, and the table is associative. Yet it is not a category: no arrow leaves all the others unchanged. Change as few cells as you can so that one of them does.',
      done: 'One arrow now copies the headings, in its row and in its column. That is all it takes to be an identity. (Changing a single cell is enough. Four of the 16 possible tables work.)' },
    { name: '3. Brackets that matter', objects: [['X', 1, 0]], ids: ['id'], arrows: [['id', 'X', 'X'], ['a', 'X', 'X'], ['b', 'X', 'X']],
      start: { 'a a': 'b', 'a b': 'a', 'b a': 'id', 'b b': 'a' },
      task: 'Composites and the identity are fine, but associativity fails. Repair the four free cells. (Of the 81 ways to fill them, 11 work.)',
      done: 'All triples agree. Try to find a second solution, for example one where a ∘ a = id, or one that behaves like adding 0, 1, 2 and starting over after 2.' },
    { name: '4. There and back', objects: [['A', 0, 0], ['B', 2, 0]], ids: ['idA', 'idB'],
      arrows: [['idA', 'A', 'A'], ['idB', 'B', 'B'], ['f', 'A', 'B'], ['g', 'B', 'A'], ['e', 'A', 'A']],
      start: { 'g f': '', 'f g': '', 'e e': '', 'e g': '', 'f e': '' },
      task: 'Five cells are blank. Start with those where only one arrow has the right ends. How many choices are left at the end?',
      done: 'This is the only solution. The ends decide three cells, and associativity decides the other two. An exercise below asks you to prove it.' },
  ].map(make);

  /* ---- Brackets ---- */
  // The five ways to bracket a ★ b ★ c ★ d. Neighbours in this list (cyclically) differ by one move.
  const SHAPES = [[[['a', 'b'], 'c'], 'd'], [['a', 'b'], ['c', 'd']], ['a', ['b', ['c', 'd']]], ['a', [['b', 'c'], 'd']], [['a', ['b', 'c']], 'd']];
  const OPS = {
    plus: { name: 'x + y, whole numbers', sign: '+', start: ['1', '2', '3', '4'], associative: true, f: (x, y) => x + y },
    join: { name: 'join as text', sign: '++', start: ['1', '2', '3', '4'], associative: true, text: true, f: (x, y) => x + y },
    max: { name: 'larger of x, y', sign: 'max', start: ['3', '1', '4', '2'], associative: true, f: Math.max },
    minus: { name: 'x − y', sign: '−', start: ['9', '4', '3', '1'], associative: false, f: (x, y) => x - y },
    mean: { name: 'average', sign: 'avg', start: ['0', '8', '4', '2'], associative: false, f: (x, y) => (x + y) / 2 },
    float: { name: 'x + y, floating point', sign: '+', start: ['0.1', '0.2', '0.3', '0.4'], associative: false, decimal: true, f: (x, y) => x + y },
  };
  const evaluate = (shape, f, v) => (typeof shape === 'string' ? v[shape] : f(evaluate(shape[0], f, v), evaluate(shape[1], f, v)));
  const show = (shape, sign, v, top = true) => typeof shape === 'string' ? String(v ? v[shape] : shape)
    : `${top ? '' : '('}${show(shape[0], sign, v, false)} ${sign} ${show(shape[1], sign, v, false)}${top ? '' : ')'}`;
  const parse = (op, s) => {
    s = s.trim();
    if (OPS[op].text) return s === '' || s.length > 6 ? null : s;
    return (OPS[op].decimal ? /^-?\d{1,6}(\.\d{1,6})?$/ : /^-?\d{1,4}$/).test(s) ? Number(s) : null;
  };
  const brackets = (op, inputs) => {
    const vals = inputs.map(s => parse(op, s));
    if (vals.includes(null)) return null;
    const v = Object.fromEntries(['a', 'b', 'c', 'd'].map((k, i) => [k, vals[i]]));
    return { v, results: SHAPES.map(s => evaluate(s, OPS[op].f, v)) };
  };

  return { composable, pairs, check, solutions, PUZZLES, SHAPES, OPS, show, brackets };
})();

(() => {
  if (!window.CatsUI) return;
  const U = window.CatsUI, L = window.CatsLogic1_2, F = window.CatsLogic;
  const esc = s => String(s).replace(/[&<>"]/g, c => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;' }[c]));
  const marker = id => `<defs><marker id="${id}" viewBox="0 0 10 10" refX="8" refY="5" markerWidth="8" markerHeight="8" markerUnits="userSpaceOnUse" orient="auto"><path d="M1,1 L9,5 L1,9" fill="none" stroke="context-stroke" stroke-width="1.5"/></marker></defs>`;

  // Dots and arrows. Arrows that share both ends are fanned out; loops go around the dot.
  function drawGraph(objects, arrows, id) {
    const K = 120, pos = Object.fromEntries(objects.map(([n, x, y]) => [n, [x * K, y * K]]));
    const cols = objects.map(o => o[1]).sort((a, b) => a - b);
    let s = '';
    const loops = {}, between = {};
    for (const a of arrows) (a[1] === a[2] ? (loops[a[1]] ??= []) : (between[a[1] + a[2]] ??= [])).push(a);
    for (const [o, group] of Object.entries(loops)) group.forEach(([n], i) => {
      const [x, y] = pos[o], step = objects.length === 1 ? 2 * Math.PI / 3 : 1.5;
      const ang = -Math.PI / 2 + (i - (group.length - 1) / 2) * step;
      const pt = (r, d) => [x + r * Math.cos(ang + d), y + r * Math.sin(ang + d)].map(v => v.toFixed(1));
      const [lx, ly] = pt(74, 0);
      s += `<g class="map"><path d="M${pt(18, -.5)} C${pt(72, -.55)} ${pt(72, .55)} ${pt(20, .5)}" marker-end="url(#${id})"/><text x="${lx}" y="${+ly + 5}">${n}</text></g>`;
    });
    for (const group of Object.values(between)) group.forEach(([n, from, to], i) => {
      const [p, q] = [pos[from], pos[to]], dir = q[0] > p[0] ? 1 : -1;
      const far = cols.filter(c => (c * K - p[0]) * (c * K - q[0]) < 0).length, back = between[to + from];
      const bend = far ? 62 + 40 * i : group.length > 1 ? (i - (group.length - 1) / 2) * 56 : back ? 30 * dir : 0;
      const mx = (p[0] + q[0]) / 2, y0 = p[1] + Math.sign(bend) * 9;
      s += `<g class="map"><path d="M${p[0] + dir * 18},${y0} Q${mx},${p[1] + bend * 1.35} ${q[0] - dir * 20},${y0}" marker-end="url(#${id})"/><text x="${mx}" y="${p[1] + bend * .68 + (bend > 0 ? 18 : -8)}">${n}</text></g>`;
    });
    for (const [n, [x, y]] of Object.entries(pos)) s += `<g class="dot"><circle cx="${x}" cy="${y}" r="16"/><text x="${x}" y="${y + 5}">${n}</text></g>`;
    const xs = Object.values(pos).map(p => p[0]), x0 = Math.min(...xs) - 95, w = Math.max(...xs) + 95 - x0;
    const label = arrows.length ? arrows.map(([n, a, b]) => `${n}: ${a} to ${b}`).join('; ') : 'no arrows';
    return `<svg viewBox="${x0} -92 ${w} ${objects.length === 1 ? 165 : 215}" style="max-width:${w * 1.15}px;margin:auto" role="img" aria-label="Diagram. ${label}">${marker(id)}${s}</svg>`;
  }

  U.register('x1_2-table', root => {
    let k = 0, p, table, arrows, touched;
    const load = i => { k = i; p = L.PUZZLES[i]; table = { ...p.table }; arrows = [...p.arrows]; touched = false; };
    const ends = n => { const a = arrows.find(x => x[0] === n); return `${a[1]} → ${a[2]}`; };
    const addExtra = () => {
      const next = p.extra?.[arrows.length - p.arrows.length];
      if (!next) return;
      arrows.push(next);
      for (const e of p.ids) { if (L.composable(arrows, e, next[0])) table[`${e} ${next[0]}`] = next[0]; if (L.composable(arrows, next[0], e)) table[`${next[0]} ${e}`] = next[0]; }
    };
    const some = (xs, f) => xs.slice(0, 2).map(f).join(' ') + (xs.length > 2 ? ` And ${xs.length - 2} more.` : '');
    load(0);
    const draw = U.mount(root, () => {
      const r = L.check({ objects: p.objects, arrows, table });
      const bad = new Set([...r.wrongEnds.map(([g, f]) => `${g} ${f}`), ...(r.assoc[0] ? [[r.assoc[0].h, r.assoc[0].g], [r.assoc[0].g, r.assoc[0].f], [r.assoc[0].hg, r.assoc[0].f], [r.assoc[0].h, r.assoc[0].gf]].map(c => c.join(' ')) : [])]);
      const cell = (g, f) => {
        if (!L.composable(arrows, g, f)) return '<td aria-label="do not compose">·</td>';
        const key = `${g} ${f}`, cls = bad.has(key) ? 'clash' : p.open.includes(key) ? 'hot' : '';
        if (!p.open.includes(key)) return `<td class="${cls}">${table[key]}</td>`;
        return `<td class="${cls}"><select data-sel="${key}" aria-label="${g} after ${f}" style="padding:.2rem .1rem"><option value="">?</option>${arrows.map(([n]) => `<option${table[key] === n ? ' selected' : ''}>${n}</option>`).join('')}</select></td>`;
      };
      const ns = arrows.map(a => a[0]);
      const grid = `<div class="table"><table class="grid-table"><tr><th>g ∘ f</th>${ns.map(n => `<th scope="col">${n}</th>`).join('')}</tr>${ns.map(g => `<tr><th scope="row">${g}</th>${ns.map(f => cell(g, f)).join('')}</tr>`).join('')}</table></div>`;
      const compOk = !r.blank.length && !r.wrongEnds.length;
      const compText = compOk ? 'Composition: every composable pair has a composite with the right ends.'
        : `Composition: ${r.wrongEnds.length ? some(r.wrongEnds, ([g, f, x]) => `${g} ∘ ${f} cannot be ${x}: it must go ${ends(f).split(' ')[0]} → ${ends(g).split(' ')[2]}, and ${x} goes ${ends(x)}.`) : `still blank: ${r.blank.map(([g, f]) => `${g} ∘ ${f}`).join(', ')}.`}`;
      const noId = r.identities.filter(i => !i.id);
      const idText = !noId.length ? `Identity: ${r.identities.map(i => `${i.id} works for ${i.o}`).join(', ')}.`
        : `Identity: ${noId.map(i => i.tried.map(t => { const x = t.fails[0]; return `${t.e} is not an identity on ${i.o}, because ${x.g} ∘ ${x.f} ${x.got ? `is ${x.got}` : 'is blank'} and should be ${x.want}.`; }).join(' ')).join(' ')}`;
      const a = r.assoc[0], seen = r.triples - r.skipped;
      const assocText = a ? `Associativity: fails for ${r.assoc.length} of ${r.triples} triples. For example (${a.h} ∘ ${a.g}) ∘ ${a.f} = ${a.hg} ∘ ${a.f} = ${a.left}, but ${a.h} ∘ (${a.g} ∘ ${a.f}) = ${a.h} ∘ ${a.gf} = ${a.right}. (The cells involved are marked.)`
        : r.skipped ? `Associativity: no contradiction so far, but ${r.skipped} of ${r.triples} triples cannot be evaluated yet.` : `Associativity: all ${r.triples} triples agree.`;
      const more = p.extra && arrows.length < p.arrows.length + p.extra.length ? U.button(`Add an arrow ${p.extra[0][1]} → ${p.extra[0][2]}`, null, 'data-act="add"') : '';
      return `<h4>Repair the table</h4>
<p>The row is the second arrow, the column the first, and the cell is their composite. A dot means that the ends do not meet. The shaded cells are yours to fill.</p>
<div class="bar">${L.PUZZLES.map((q, i) => U.button(q.name, i === k, `data-act="load:${i}"`)).join('')}</div>
<p><b>${p.task}</b></p>
${drawGraph(p.objects, arrows.filter(x => !p.ids.includes(x[0])), 'm12t')}
${p.ids.length ? '<p>The identity arrows are in the table but not in the picture.</p>' : ''}
<div class="bar">${more}${U.button('Start this one again', null, `data-act="load:${k}"`)}</div>${grid}
<ul class="checks" aria-live="polite"><li>${U.verdict(compOk, compText)}</li><li>${U.verdict(!noId.length, idText)}</li><li>${a || !r.skipped ? U.verdict(!a, assocText) : `<b>…</b> ${assocText}`}</li>
<li>${r.isCategory ? `<b class="ok">This is a category.</b> ${p.done}` : '<b>Not a category yet.</b>'}</li></ul>`;
    }, d => { if (d.act === 'add') addExtra(); else if (d.act?.startsWith('load:')) load(+d.act.slice(5)); else return false; });
    root.addEventListener('change', e => { const key = e.target.dataset.sel; if (key) { table[key] = e.target.value; draw(); } });
  });

  U.register('x1_2-brackets', root => {
    let op = 'minus';
    const ids = ['a', 'b', 'c', 'd'];
    root.innerHTML = `<h4>Five ways to bracket four things</h4>
<p>Choose an operation and four values. Each corner is one way to bracket them. Each edge is a single use of the law (x ★ y) ★ z = x ★ (y ★ z), where x, y, z may themselves be bracketed groups.</p>
<div class="bar" data-ops></div><div class="bar">${ids.map(i => `<label>${i} <input data-in="${i}" size="6" autocomplete="off" style="font:inherit;color:inherit;background:var(--bg);border:1px solid var(--line);border-radius:6px;padding:.25rem .4rem;width:4.6rem"></label>`).join('')}</div><div data-out aria-live="polite"></div>`;
    const inputs = [...root.querySelectorAll('[data-in]')];
    const update = () => {
      root.querySelector('[data-ops]').innerHTML = Object.entries(L.OPS).map(([k, o]) => U.button(o.name, k === op, `data-op="${k}"`)).join('');
      const o = L.OPS[op], r = L.brackets(op, inputs.map(i => i.value)), out = root.querySelector('[data-out]');
      if (!r) { out.innerHTML = `<p class="no">Fill all four boxes with ${o.text ? 'one to six characters' : o.decimal ? 'numbers such as 0.1' : 'whole numbers of at most four digits'}.</p>`; return; }
      const distinct = [...new Set(r.results)], P = L.SHAPES.map((_, i) => { const t = -Math.PI / 2 + i * 2 * Math.PI / 5; return [260 + 150 * Math.cos(t), 150 + 112 * Math.sin(t)]; });
      let s = '';
      P.forEach((p, i) => { const q = P[(i + 1) % 5], eq = r.results[i] === r.results[(i + 1) % 5]; s += `<line x1="${p[0]}" y1="${p[1]}" x2="${q[0]}" y2="${q[1]}" stroke="var(--${eq ? 'good' : 'bad'})" stroke-width="2.5"${eq ? '' : ' stroke-dasharray="4 5"'}/><text x="${(p[0] + q[0]) / 2}" y="${(p[1] + q[1]) / 2 + 6}" text-anchor="middle" style="font:700 19px var(--sans);fill:var(--${eq ? 'good' : 'bad'});stroke:var(--panel);stroke-width:7px;paint-order:stroke">${eq ? '=' : '≠'}</text>`; });
      P.forEach((p, i) => { s += `<circle cx="${p[0]}" cy="${p[1]}" r="17" fill="var(--panel)" stroke="var(--soft)" stroke-width="1.5"/><text x="${p[0]}" y="${p[1] + 5}" text-anchor="middle" style="font:14px var(--sans);fill:var(--ink)">${i + 1}</text>`; });
      const verdict = o.associative
        ? `All five agree, and they do for all values, because this operation is associative. So you may drop the brackets and write a ${o.sign} b ${o.sign} c ${o.sign} d.`
        : distinct.length > 1 ? `${distinct.length} different results from the same four values in the same order. Without brackets, “a ${o.sign} b ${o.sign} c ${o.sign} d” has no definite meaning${op === 'minus' ? ' until a convention picks one. (The usual convention for minus is number 1.)' : '.'}`
        : 'For these values all five agree. That proves nothing: the law must hold for every choice of values. Change one value and see.';
      out.innerHTML = `<svg viewBox="80 14 360 262" style="max-width:380px;margin:auto" role="img" aria-label="Pentagon joining the five bracketings">${s}</svg>
<div class="table"><table><tr><th></th><th>Brackets</th><th>With your values</th><th>Result</th></tr>${L.SHAPES.map((x, i) => `<tr><td>${i + 1}</td><td style="white-space:nowrap">${esc(L.show(x, '★'))}</td><td>${esc(L.show(x, o.sign, r.v))}</td><td><b>${esc(r.results[i])}</b></td></tr>`).join('')}</table></div><p>${verdict}</p>`;
    };
    const choose = k => { op = k; inputs.forEach((i, n) => { i.value = L.OPS[op].start[n]; }); update(); };
    root.addEventListener('input', e => { if (e.target.dataset.in) update(); });
    root.addEventListener('click', e => { const k = e.target.dataset?.op; if (k) { choose(k); root.querySelector(`[data-op="${k}"]`).focus({ preventScroll: true }); } });
    choose('minus');
  });

  U.register('x1_2-forget', root => {
    const NAMES = [['1', '2'], ['p', 'q'], ['x', 'y']], sub = i => '₁₂₃₄'[i];
    let size = [2, 2, 2], glasses = false, fi = 0, gi = 0;
    U.mount(root, () => {
      const [nA, nB, nC] = size, [A, B, C] = NAMES.map((n, i) => n.slice(0, size[i]));
      const fs = [...F.functions(nA, nB)], gs = [...F.functions(nB, nC)], hs = [...F.functions(nA, nC)];
      const f = fs[fi], g = gs[gi], both = f && g, h = both ? F.compose(g, f) : null, hn = x => 'h' + sub(hs.findIndex(y => F.same(x, y)));
      const outs = (m, T) => (m.length ? m.map(i => T[i]).join(' ') : '(empty)');
      const cell = (i, j) => { const c = F.compose(gs[i], fs[j]), on = i === gi && j === fi; return `<td><button data-cell="${i},${j}" aria-pressed="${on}" style="width:auto;padding:0 .5rem" aria-label="g${sub(i)} after f${sub(j)}">${glasses ? hn(c) : outs(c, C)}</button></td>`; };
      const table = fs.length && gs.length ? `<div class="table"><table class="grid-table"><tr><th>g ∘ f</th>${fs.map((m, j) => `<th scope="col">f${sub(j)}${glasses ? '' : `<br>${outs(m, B)}`}</th>`).join('')}</tr>${gs.map((m, i) => `<tr><th scope="row">g${sub(i)}${glasses ? '' : `<br>${outs(m, C)}`}</th>${fs.map((_, j) => cell(i, j)).join('')}</tr>`).join('')}</table></div>` : '';
      const stepper = ['A', 'B', 'C'].map((n, i) => `<span>${n}:</span>${[0, 1, 2].map(v => `<button data-act="size:${i}${v}" aria-pressed="${size[i] === v}" aria-label="${v} elements in ${n}">${v}</button>`).join('')}`).join('');
      let picture, text;
      if (!glasses) {
        picture = U.drawSets([{ name: 'A', items: A }, { name: 'B', items: B }, { name: 'C', items: C }], [...(f ?? []).map((t, i) => ({ from: [0, i], to: [1, t], cls: 'a' })), ...(g ?? []).map((t, i) => ({ from: [1, i], to: [2, t], cls: 'c' }))], () => false, null);
        text = !both ? `There is no function ${!f ? 'A → B' : 'B → C'}: ${!f ? 'A' : 'B'} has elements that must go somewhere, and ${!f ? 'B' : 'C'} is empty. So no composable pair exists here, and this block of the table is empty.`
          : nA ? `Follow the elements: ${A.map((a, i) => `${a} ↦ ${B[f[i]]} ↦ ${C[g[f[i]]]}`).join(', ')}. So g${sub(gi)} ∘ f${sub(fi)} is the function ${A.map((a, i) => `${a} ↦ ${C[h[i]]}`).join(', ')}.`
          : `A is empty, so there is exactly one function f₁ out of it: the one with nothing to do. The composite has nothing to do either.`;
        text += ' In the table, a function is written as the list of its outputs.';
      } else {
        const show = [...(f ? [[`f${sub(fi)}`, 'A', 'B']] : []), ...(g ? [[`g${sub(gi)}`, 'B', 'C']] : []), ...(both ? [[hn(h), 'A', 'C']] : [])];
        picture = drawGraph([['A', 0, 0], ['B', 1.5, 0], ['C', 3, 0]], show, 'm12f');
        const cells = {}; if (both) for (const x of gs) for (const y of fs) (cells[hn(F.compose(x, y))] ??= []).push(1);
        const repeat = Object.entries(cells).find(([, v]) => v.length > 1);
        text = `Arrows A → B: ${fs.length}. Arrows B → C: ${gs.length}. Arrows A → C: ${hs.length}. ${both ? `The table says that g${sub(gi)} ∘ f${sub(fi)} = ${hn(h)}, and nothing here can tell you why.${repeat ? ` The name ${repeat[0]} occurs ${repeat[1].length} times: different pairs may have the same composite.` : ''}` : 'With no composable pair, this block of the table is empty. Even that is information.'}`;
      }
      return `<h4>Build a corner of Set, then forget</h4>
<p>Choose how many elements the three sets have. ${both ? 'Click a cell of the table to see that pair of functions. ' : ''}Then put on the category glasses.</p>
<div class="bar">${stepper}</div>
<div class="bar">${U.button('Microscope: sets and functions', !glasses, 'data-act="micro"')}${U.button('Category glasses', glasses, 'data-act="glasses"')}</div>
${picture}${table}<p aria-live="polite">${text}</p>`;
    }, d => {
      if (d.cell) [gi, fi] = d.cell.split(',').map(Number);
      else if (d.act === 'micro') glasses = false;
      else if (d.act === 'glasses') glasses = true;
      else if (d.act?.startsWith('size:')) { size[+d.act[5]] = +d.act[6]; fi = gi = 0; }
      else return false;
    });
  });
})();
