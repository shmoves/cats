// Interactive parts. CatsLogic is pure and tested in test/logic.test.mjs; the rest draws it.
window.CatsLogic = (() => {
  // A function between finite sets is an array: f[i] is the index of the image of element i.
  const compose = (g, f) => f.map(i => (i === null ? null : g[i]));
  const same = (p, q) => p.length === q.length && p.every((v, i) => v === q[i]);
  function* functions(n, m) {
    const f = Array(n).fill(0);
    if (n > 0 && m === 0) return;
    for (;;) {
      yield [...f];
      let i = n - 1;
      while (i >= 0 && ++f[i] === m) f[i--] = 0;
      if (i < 0) return;
    }
  }
  const relation = (nA, nB, pairs) => {
    const outs = Array.from({ length: nA }, (_, a) => pairs.filter(p => p[0] === a).map(p => p[1]));
    const ins = Array.from({ length: nB }, (_, b) => pairs.filter(p => p[1] === b).map(p => p[0]));
    const forks = outs.flatMap((o, a) => (o.length > 1 ? [a] : [])), lonely = outs.flatMap((o, a) => (o.length ? [] : [a]));
    return { forks, lonely, isFunction: !forks.length && !lonely.length,
      merged: ins.flatMap((o, b) => (o.length > 1 ? [b] : [])), missed: ins.flatMap((o, b) => (o.length ? [] : [b])), ins };
  };
  // All pairs g1 != g2 : B -> C, and how many of them f fails to tell apart.
  const epiCount = (f, nB, nC) => {
    const gs = [...functions(nB, nC)];
    let distinct = 0, fooled = 0;
    for (let i = 0; i < gs.length; i++) for (let j = i + 1; j < gs.length; j++) {
      distinct++;
      if (same(compose(gs[i], f), compose(gs[j], f))) fooled++;
    }
    return { arrows: gs.length, distinct, fooled };
  };
  const inverseCount = (f, nB) => {
    let left = 0, right = 0, both = 0, total = 0;
    for (const g of functions(nB, f.length)) {
      const l = compose(g, f).every((v, i) => v === i), r = compose(f, g).every((v, i) => v === i);
      total++; left += l; right += r; both += l && r;
    }
    return { total, left, right, both };
  };

  // A finite category: arrows [name, from, to] without identities, and a table "g f" -> composite.
  const category = c => {
    const arrows = [...c.objects.map(o => ({ name: 'id' + o[0], from: o[0], to: o[0], identity: true })), ...c.arrows.map(([name, from, to]) => ({ name, from, to }))];
    const get = n => arrows.find(a => a.name === n);
    const comp = (g, f) => {
      if (get(f).to !== get(g).from) return null;
      if (get(f).identity) return g;
      if (get(g).identity) return f;
      return c.table[`${g} ${f}`];
    };
    const collisions = (list, act) => {
      const out = [];
      for (let i = 0; i < list.length; i++) for (let j = i + 1; j < list.length; j++) {
        const p = list[i], q = list[j];
        if (p.from === q.from && p.to === q.to && act(p.name) === act(q.name)) out.push([p.name, q.name, act(p.name)]);
      }
      return out;
    };
    return { arrows, get, comp,
      epiFailures: f => collisions(arrows.filter(g => g.from === get(f).to), g => comp(g, f)),
      monoFailures: f => collisions(arrows.filter(g => g.to === get(f).from), g => comp(f, g)),
      inverse: f => arrows.find(g => g.from === get(f).to && g.to === get(f).from && comp(g.name, f) === 'id' + get(f).from && comp(f, g.name) === 'id' + get(f).to)?.name ?? null,
      lawErrors: () => {
        const bad = [];
        for (const f of arrows) for (const g of arrows) {
          if (f.to !== g.from) continue;
          const gf = get(comp(g.name, f.name));
          if (!gf || gf.from !== f.from || gf.to !== g.to) { bad.push(`${g.name} after ${f.name}`); continue; }
          for (const h of arrows) if (g.to === h.from && comp(h.name, gf.name) !== comp(comp(h.name, g.name), f.name)) bad.push(`(${h.name} ${g.name}) ${f.name}`);
        }
        return bad;
      } };
  };
  const CATEGORIES = [
    { name: 'One arrow (the order lo ≤ hi)', objects: [['A', 0, 0], ['B', 2, 0]], arrows: [['f', 'A', 'B']], table: {},
      note: 'Nothing here can tell arrows apart, because no two different arrows ever run in parallel. So every arrow passes the test for free, and f is epi and mono without being an isomorphism.' },
    { name: 'A fork', objects: [['A', 0, 0], ['B', 1.5, 0], ['C', 3, 0]], arrows: [['f', 'A', 'B'], ['g₁', 'B', 'C'], ['g₂', 'B', 'C'], ['h', 'A', 'C']], table: { 'g₁ f': 'h', 'g₂ f': 'h' },
      note: 'This is the picture from the lecture, shrunk to the bare minimum: g₁ and g₂ are different, yet both become h after f.' },
    { name: 'A pair of inverses', objects: [['A', 0, 0], ['B', 2, 0]], arrows: [['f', 'A', 'B'], ['g', 'B', 'A']], table: { 'g f': 'idA', 'f g': 'idB' },
      note: 'The smallest category containing an isomorphism between two different objects.' },
    { name: 'All functions Bool → Bool', objects: [['X', 1, 0]], arrows: [['not', 'X', 'X'], ['true', 'X', 'X'], ['false', 'X', 'X']],
      table: { 'not not': 'idX', 'not true': 'false', 'not false': 'true', 'true not': 'true', 'true true': 'true', 'true false': 'true', 'false not': 'false', 'false true': 'false', 'false false': 'false' },
      note: 'One object, four arrows (true and false are the constant functions). The epis are exactly the surjective functions idX and not, and you can tell from the table alone.' },
    { name: 'A section and its retraction', objects: [['A', 0, 0], ['B', 2, 0]], arrows: [['r', 'A', 'B'], ['s', 'B', 'A'], ['e', 'A', 'A']],
      table: { 'r s': 'idB', 's r': 'e', 'e e': 'e', 'e s': 's', 'r e': 'r' },
      note: 'r after s is an identity, but s after r is not. So r is epi, s is mono, and neither is an isomorphism.' },
  ];
  return { compose, same, functions, relation, epiCount, inverseCount, category, CATEGORIES };
})();

(() => {
  const L = window.CatsLogic;
  const list = xs => xs.join(', ');
  const verdict = (good, text) => `<span class="${good ? 'ok' : 'no'}">${good ? '✓' : '✗'}</span> ${text}`;
  const button = (label, pressed, data) => `<button ${data}${pressed === null ? '' : ` aria-pressed="${pressed}"`}>${label}</button>`;

  // Draws sets as columns of dots. arrows: {from:[col,i], to:[col,i], cls}
  function drawSets(cols, arrows, clickable, selected, halo = []) {
    const W = 520, gap = 46, max = Math.max(...cols.map(c => c.items.length)), H = max * gap + 62;
    const x = c => 75 + c * ((W - 150) / (cols.length - 1));
    const y = (c, i) => 48 + (max * gap) / 2 + (i - (cols[c].items.length - 1) / 2) * gap;
    const has = (set, c, i) => set?.some(p => p[0] === c && p[1] === i);
    let s = `<svg viewBox="0 0 ${W} ${H}"><defs><marker id="mh" viewBox="0 0 10 10" refX="8" refY="5" markerWidth="8" markerHeight="8" orient="auto"><path d="M1,1 L9,5 L1,9" fill="none" stroke="context-stroke" stroke-width="1.5"/></marker></defs>`;
    cols.forEach((c, k) => { s += `<rect class="blob" x="${x(k) - 38}" y="30" width="76" height="${H - 36}" rx="38"/><text class="blob-label" x="${x(k)}" y="20">${c.name}</text>`; });
    for (const a of arrows) {
      const x1 = x(a.from[0]), y1 = y(...a.from), x2 = x(a.to[0]), y2 = y(...a.to) + (a.shift ?? 0), l = Math.hypot(x2 - x1, y2 - y1), ux = (x2 - x1) / l, uy = (y2 - y1) / l;
      s += `<g class="map ${a.cls ?? ''}"><path d="M${x1 + ux * 19},${y1 + uy * 19 + (a.shift ?? 0)} L${x2 - ux * 21},${y2 - uy * 21}" marker-end="url(#mh)"/></g>`;
    }
    cols.forEach((c, k) => c.items.forEach((t, i) => {
      const can = clickable(k), sel = selected && selected[0] === k && selected[1] === i;
      s += `<g class="dot${sel ? ' sel' : ''}${has(halo, k, i) ? ' halo' : ''}"${can ? ` role="button" tabindex="0" aria-pressed="${!!sel}" aria-label="${t} in ${c.name}"` : ''} data-dot="${k},${i}"><circle cx="${x(k)}" cy="${y(k, i)}" r="17"/><text x="${x(k)}" y="${y(k, i) + 4.5}">${t}</text></g>`;
    }));
    return s + '</svg>';
  }
  // Redraws lose keyboard focus, so find the same control again afterwards.
  function mount(root, view, act) {
    const draw = () => {
      const d = root.contains(document.activeElement) ? { ...document.activeElement.dataset } : null;
      root.innerHTML = view();
      if (d) { const [k, v] = Object.entries(d)[0] ?? []; if (k) root.querySelector(`[data-${k}="${CSS.escape(v)}"]`)?.focus({ preventScroll: true }); }
    };
    const go = e => {
      const t = e.target.closest('[data-dot],[data-act],[data-cell],[data-arrow]');
      if (t && root.contains(t) && act(t.dataset) !== false) draw();
    };
    root.addEventListener('click', go);
    root.addEventListener('keydown', e => { if ((e.key === 'Enter' || e.key === ' ') && e.target.matches('g[role=button]')) { e.preventDefault(); go(e); } });
    draw();
    return draw;
  }

  const W = {
    relation(root) {
      const presets = {
        'Friends': [['Ana', 'Ben', 'Cy'], ['Dee', 'Eli', 'Flo'], [[0, 0], [0, 1], [2, 1]]],
        'isEven': [['0', '1', '2', '3'], ['true', 'false'], [[0, 0], [1, 1], [2, 0], [3, 1]]],
        'n ↦ 2n': [['0', '1', '2'], ['0', '1', '2', '3', '4'], [[0, 0], [1, 2], [2, 4]]],
        'Empty relation': [['a', 'b'], ['1', '2'], []],
      };
      let A, B, pairs, sel = null, which;
      const load = n => { which = n; [A, B, pairs] = structuredClone(presets[n]); sel = null; };
      const toggle = (a, b) => { const i = pairs.findIndex(p => p[0] === a && p[1] === b); i < 0 ? pairs.push([a, b]) : pairs.splice(i, 1); };
      load('Friends');
      mount(root, () => {
        const r = L.relation(A.length, B.length, pairs);
        const arrows = pairs.map(([a, b]) => ({ from: [0, a], to: [1, b], cls: r.forks.includes(a) ? 'bad' : 'a' }));
        const grid = `<div class="table"><table class="grid-table"><tr><th></th>${B.map(b => `<th scope="col">${b}</th>`).join('')}</tr>${A.map((a, i) => `<tr><th scope="row">${a}</th>${B.map((b, j) => { const on = pairs.some(p => p[0] === i && p[1] === j); return `<td>${button(on ? '●' : '', on, `data-cell="${i},${j}" aria-label="pair (${a}, ${b})"`)}</td>`; }).join('')}</tr>`).join('')}</table></div>`;
        return `<h4>Relation lab: when is a relation a function?</h4>
<p>Click a point on the left, then one on the right, to add or remove an arrow. Or click a cell: the grid is the whole Cartesian product, and the filled cells are your subset.</p>
<div class="bar">${Object.keys(presets).map(n => button(n, n === which, `data-act="load:${n}"`)).join('')}${button('Turn it around', null, 'data-act="flip"')}</div>
<div class="cols"><div>${drawSets([{ name: 'S₁', items: A }, { name: 'S₂', items: B }], arrows, () => true, sel)}</div><div>${grid}</div></div>
<ul class="checks" aria-live="polite">
<li>${verdict(true, `A relation: ${pairs.length} of the ${A.length * B.length} possible pairs. Any subset counts.`)}</li>
<li>${verdict(!r.forks.length, r.forks.length ? `Single-valued: no, ${list(r.forks.map(a => A[a]))} has several arrows leaving it.` : 'Single-valued: no point on the left has two arrows leaving it.')}</li>
<li>${verdict(!r.lonely.length, r.lonely.length ? `Total: no, ${list(r.lonely.map(a => A[a]))} has no arrow leaving it.` : 'Total: every point on the left has an arrow leaving it.')}</li>
<li>${r.isFunction ? `<b>So this is a function S₁ → S₂.</b> Image: {${list(B.filter((_, b) => !r.missed.includes(b)))}}. ${r.merged.length ? `Not injective, because ${list(r.merged.map(b => B[b]))} is hit more than once.` : 'Injective.'} ${r.missed.length ? `Not surjective, because it misses ${list(r.missed.map(b => B[b]))}.` : 'Surjective.'}` : '<b>So this is not a function S₁ → S₂.</b>'}</li></ul>`;
      }, d => {
        if (d.cell) return void toggle(...d.cell.split(',').map(Number));
        if (d.act === 'flip') { [A, B] = [B, A]; pairs = pairs.map(([a, b]) => [b, a]); sel = null; which = null; return; }
        if (d.act) return load(d.act.slice(5));
        const [c, i] = d.dot.split(',').map(Number);
        if (c === 0) sel = sel?.[1] === i ? null : [0, i];
        else if (sel) toggle(sel[1], i); else return false;
      });
    },

    inverse(root) {
      const presets = { 'One-to-one': [3, 3, [1, 2, 0]], 'Collapses': [3, 2, [0, 0, 1]], 'Misses a point': [2, 3, [0, 2]], 'Does both': [3, 3, [0, 0, 2]] };
      let nA, nB, f, g, sel = null, which;
      const load = n => { which = n; [nA, nB, f] = presets[n]; g = Array(nB).fill(null); sel = null; };
      load('One-to-one');
      const a = i => 'x' + '₁₂₃'[i], b = i => 'y' + '₁₂₃'[i];
      mount(root, () => {
        const gf = L.compose(g, f), fg = g.map(i => (i === null ? null : f[i])), full = !g.includes(null), n = L.inverseCount(f, nB);
        const row = (from, mid, to, name) => `<tr><td>${name(from)} → ${mid ?? '?'} → ${to === null ? '?' : name(to)}</td><td>${to === null ? '' : to === from ? '<span class="ok">✓ back home</span>' : '<span class="no">✗ somewhere else</span>'}</td></tr>`;
        const why = n.both ? 'Exactly one g works on both sides. Inverses are unique, as an exercise below proves for every category.'
          : n.left ? `No g works on both sides, but ${n.left} of them satisfy g ∘ f = id. For the missed point, every choice of g is arbitrary, and f ∘ g cannot come back to it.`
          : n.right ? `No g works on both sides, but ${n.right} of them satisfy f ∘ g = id. Each picks one representative of the collapsed points, and the others cannot get home.`
          : 'No g achieves even one of the two equations: f both collapses and misses.';
        return `<h4>Undo f, if you can</h4>
<p>f is fixed (orange). Build g (green, dashed): click a point of B, then the point of A it should go to.</p>
<div class="bar">${Object.keys(presets).map(k => button(k, k === which, `data-act="load:${k}"`)).join('')}</div>
<div class="cols"><div>${drawSets([{ name: 'A', items: f.map((_, i) => a(i)) }, { name: 'B', items: g.map((_, i) => b(i)) }], [...f.map((t, i) => ({ from: [0, i], to: [1, t], cls: 'a', shift: -5 })), ...g.flatMap((t, i) => (t === null ? [] : [{ from: [1, i], to: [0, t], cls: 'c', shift: 5 }]))], () => true, sel)}</div>
<div aria-live="polite"><b>g ∘ f, starting in A</b><div class="table"><table>${gf.map((t, i) => row(i, b(f[i]), t, a)).join('')}</table></div><b>f ∘ g, starting in B</b><div class="table"><table>${fg.map((t, i) => row(i, g[i] === null ? null : a(g[i]), t, b)).join('')}</table></div></div></div>
${full ? `<p><b>There are ${n.total} functions B → A in total.</b> ${why}</p>` : ''}`;
      }, d => {
        if (d.act) return load(d.act.slice(5));
        const [c, i] = d.dot.split(',').map(Number);
        if (c === 1) sel = sel?.[1] === i ? null : [1, i];
        else if (sel) { g[sel[1]] = i; sel = null; } else return false;
      });
    },

    epi(root) {
      const presets = { 'f misses a point': [0, 1, 1], 'f is surjective': [0, 1, 2], 'f is constant': [1, 1, 1] };
      let f, g, sel, which, counts;
      const load = n => { which = n; f = presets[n]; g = [[0, 1, 0], [0, 1, 0]]; sel = null; counts = false; };
      load('f misses a point');
      const x = i => 'x' + '₁₂₃'[i], y = i => 'y' + '₁₂₃'[i], z = i => 'z' + '₁₂'[i];
      let active = 0;
      mount(root, () => {
        const halo = [0, 1, 2].filter(b => !f.includes(b)), c1 = L.compose(g[0], f), c2 = L.compose(g[1], f), agree = L.same(c1, c2), equal = L.same(g[0], g[1]);
        const arrows = [...f.map((t, i) => ({ from: [0, i], to: [1, t], cls: 'a' })), ...g.flatMap((h, k) => h.map((t, i) => ({ from: [1, i], to: [2, t], cls: k ? 'c' : 'b', shift: k ? 5 : -5 })))];
        const cell = (p, q, n) => `<td class="${p === q ? '' : 'clash'}">${n(p)}</td><td class="${p === q ? '' : 'clash'}">${n(q)}</td>`;
        const result = agree && !equal ? `<b class="ok">You fooled f.</b> g₁ ≠ g₂, yet g₁ ∘ f = g₂ ∘ f. This one pair is a complete proof that f is not epi.`
          : agree ? `The composites agree, but so do g₁ and g₂ themselves. Try to make g₁ and g₂ different without disturbing the composites.${halo.length ? '' : ' If you cannot, ask why: which points of B does f miss?'}`
          : 'The composites differ, so f noticed the difference between g₁ and g₂.';
        let table = '';
        if (counts) table = `<div class="table"><table><tr><th>Size of C</th><th>Functions B → C</th><th>Pairs with g₁ ≠ g₂</th><th>Pairs that fool f</th></tr>${[0, 1, 2, 3].map(n => { const r = L.epiCount(f, 3, n); return `<tr><td>${n}</td><td>${r.arrows}</td><td>${r.distinct}</td><td class="${r.fooled ? 'clash' : ''}">${r.fooled}</td></tr>`; }).join('')}</table></div>
<p>${halo.length ? 'With at most one element in C there is nothing to tell apart, so small test objects miss the problem. From size 2 on, f is caught.' : 'No pair fools f at any of these sizes. The definition asks for this at <em>every</em> C, which no table can finish checking. That takes a proof.'}</p>`;
        return `<h4>Can you fool f?</h4>
<p>Goal: try to make g₁ and g₂ different while keeping g₁ ∘ f = g₂ ∘ f. Choose which g to edit, then click a point of B and its new target in C.</p>
<div class="bar">${Object.keys(presets).map(k => button(k, k === which, `data-act="load:${k}"`)).join('')}</div>
<div class="bar">${button('Edit g₁ (blue)', active === 0, 'data-act="g0"')}${button('Edit g₂ (green)', active === 1, 'data-act="g1"')}</div>
${drawSets([{ name: 'A', items: [0, 1, 2].map(x) }, { name: 'B', items: [0, 1, 2].map(y) }, { name: 'C', items: [0, 1].map(z) }], arrows, c => c > 0, sel, halo.map(b => [1, b]))}
<div class="cols" style="grid-template-columns:repeat(auto-fit,minmax(12rem,1fr))"><div class="table"><table><tr><th>on B</th><th>g₁</th><th>g₂</th></tr>${[0, 1, 2].map(i => `<tr><td>${y(i)}${halo.includes(i) ? ' (missed by f)' : ''}</td>${cell(g[0][i], g[1][i], z)}</tr>`).join('')}</table></div>
<div class="table"><table><tr><th>on A</th><th>g₁ ∘ f</th><th>g₂ ∘ f</th></tr>${[0, 1, 2].map(i => `<tr><td>${x(i)}</td>${cell(c1[i], c2[i], z)}</tr>`).join('')}</table></div></div>
<p aria-live="polite">${result}</p>
<div class="bar">${button(counts ? 'Hide the count' : 'Try every g₁ and g₂', null, 'data-act="count"')}</div>${table}`;
      }, d => {
        if (d.act === 'count') return void (counts = !counts);
        if (d.act === 'g0' || d.act === 'g1') return void (active = +d.act[1]);
        if (d.act) return load(d.act.slice(5));
        const [c, i] = d.dot.split(',').map(Number);
        if (c === 1) sel = sel?.[1] === i ? null : [1, i];
        else if (sel) g[active][sel[1]] = i; else return false;
      });
    },

    category(root) {
      let k = 0, pick = 'f';
      const U = 120;
      const draw = mount(root, () => {
        const c = L.CATEGORIES[k], C = L.category(c), f = C.get(pick), pos = Object.fromEntries(c.objects.map(([n, x, y]) => [n, [x * U, y * U]]));
        const epi = C.epiFailures(pick), mono = C.monoFailures(pick), inv = C.inverse(pick);
        const groups = {};
        for (const a of c.arrows) (groups[[a[1], a[2]].sort().join()] ??= []).push(a);
        let s = '';
        for (const group of Object.values(groups)) group.forEach(([n, from, to], i) => {
          const [p, q] = [pos[from], pos[to]];
          const hot = n === pick ? ' hot' : '', attrs = `class="map${hot}" role="button" tabindex="0" aria-pressed="${n === pick}" aria-label="arrow ${n} from ${from} to ${to}" data-arrow="${n}"`;
          if (from === to) {
            const only = group.length === 1, ang = only ? -Math.PI / 2 : -Math.PI / 2 + (i - (group.length - 1) / 2) * (2 * Math.PI / 3), pt = (r, d) => [p[0] + r * Math.cos(ang + d), p[1] + r * Math.sin(ang + d)].map(v => v.toFixed(1)).join();
            const d = `M${pt(18, -.5)} C${pt(82, -.55)} ${pt(82, .55)} ${pt(20, .5)}`, [lx, ly] = pt(80, 0).split(',');
            s += `<g ${attrs}><path class="hit" d="${d}"/><path d="${d}" marker-end="url(#mh)"/><text x="${lx}" y="${+ly + 5}">${n}</text></g>`;
          } else {
            const long = Math.abs(p[0] - q[0]) > 2.5 * U, dir = q[0] > p[0] ? 1 : -1, bend = long ? 95 : group.length === 1 ? 0 : from === group[0][1] && to === group[0][2] ? (group.some(a => a[1] !== from) ? 34 * dir : i ? 34 : -34) : 34 * dir;
            const mx = (p[0] + q[0]) / 2, my = p[1] + bend, off = bend ? Math.sign(bend) : -1;
            const y0 = p[1] + Math.sign(bend) * 9, d = `M${p[0] + dir * 18},${y0} Q${mx},${my + bend * .35} ${q[0] - dir * 20},${y0}`;
            s += `<g ${attrs}><path class="hit" d="${d}"/><path d="${d}" marker-end="url(#mh)"/><text x="${mx}" y="${p[1] + bend * .68 + off * 13 + 5}">${n}</text></g>`;
          }
        });
        for (const [n, [x, y]] of Object.entries(pos)) s += `<g class="dot"><circle cx="${x}" cy="${y}" r="16"/><text x="${x}" y="${y + 5}">${n}</text></g>`;
        const xs = Object.values(pos).map(p => p[0]), w = Math.max(...xs) - Math.min(...xs) + 220;
        const svg = `<svg viewBox="${Math.min(...xs) - 110} -100 ${w} 200" style="max-width:${w * 1.2}px;margin:auto"><defs><marker id="mh" viewBox="0 0 10 10" refX="8" refY="5" markerWidth="8" markerHeight="8" markerUnits="userSpaceOnUse" orient="auto"><path d="M1,1 L9,5 L1,9" fill="none" stroke="context-stroke" stroke-width="1.5"/></marker></defs>${s}</svg>`;
        const clash = new Set(epi.flat());
        const table = `<div class="table"><table class="grid-table"><tr><th>g ∘ f</th>${C.arrows.map(a => `<th class="${a.name === pick ? 'hot' : ''}" scope="col">${button(a.name, a.name === pick, `data-act="pick:${a.name}"`)}</th>`).join('')}</tr>${C.arrows.map(g => `<tr><th scope="row">${g.name}</th>${C.arrows.map(a => { const r = C.comp(g.name, a.name); return `<td class="${a.name !== pick ? '' : r && clash.has(g.name) ? 'clash' : 'hot'}">${r ?? '·'}</td>`; }).join('')}</tr>`).join('')}</table></div>`;
        return `<h4>Read it off the table</h4>
<p>A category is its arrows plus a composition table: the row is g, the column is f, the cell is g ∘ f, and a dot means they do not compose. Identities are in the table but not in the picture. Pick an arrow.</p>
<div class="bar"><label>Category: <select>${L.CATEGORIES.map((q, i) => `<option value="${i}"${i === k ? ' selected' : ''}>${q.name}</option>`).join('')}</select></label></div>
${svg}${table}
<ul class="checks" aria-live="polite">
<li>${verdict(!epi.length, epi.length ? `${pick} is not epi: ${epi.map(([p, q, r]) => `${p} ≠ ${q}, but both give ${r} after ${pick}`).join('; ')}. The column of ${pick} contains a repeat.` : `${pick} is epi: its column has no repeats, so ${pick} can always be cancelled on the right.`)}</li>
<li>${verdict(!mono.length, mono.length ? `${pick} is not mono: its row contains a repeat (${mono.map(([p, q, r]) => `${pick} ∘ ${p} = ${pick} ∘ ${q} = ${r}`).join('; ')}).` : `${pick} is mono: its row has no repeats (this is the mirror image, and the topic of Lecture 2.2).`)}</li>
<li>${verdict(!!inv, inv ? `${pick} is an isomorphism, with inverse ${inv}.` : `${pick} is not an isomorphism: no arrow ${f.to} → ${f.from} gives an identity on both sides.`)}</li></ul>
<p>${c.note}</p>`;
      }, d => { if (d.arrow) pick = d.arrow; else if (d.act) pick = d.act.slice(5); else return false; });
      root.addEventListener('change', e => { k = +e.target.value; pick = L.CATEGORIES[k].arrows[0][0]; draw(); root.querySelector('select').focus(); });
    },

    hats(root, items) {
      const names = { set: 'Set theory only', cat: 'Any category', wrong: 'Mixes them up' };
      let i = 0, answer = null, right = 0, done = false;
      mount(root, () => {
        if (done) return `<h4>Which hat?</h4><p>You got ${right} of ${items.length}.</p><div class="bar">${button('Start again', null, 'data-act="reset"')}</div>`;
        const q = items[i];
        return `<div class="quiz"><h4>Which hat? (${i + 1} of ${items.length})</h4><p>Does the sentence need elements, does it make sense in any category, or does it confuse the two?</p><blockquote>${q.text}</blockquote>
<div class="bar">${Object.entries(names).map(([k, n]) => button(n, answer === k, `data-act="say:${k}"${answer ? ' disabled' : ''}`)).join('')}</div>
<div aria-live="polite">${answer ? `<p>${answer === q.answer ? '<span class="ok">✓ Right.</span>' : `<span class="no">✗ It is “${names[q.answer]}”.</span>`} ${q.why}</p><div class="bar">${button(i + 1 < items.length ? 'Next' : 'See result', null, 'data-act="next"')}</div>` : ''}</div></div>`;
      }, d => {
        if (d.act === 'reset') { i = right = 0; answer = null; done = false; }
        else if (d.act === 'next') { answer = null; if (++i === items.length) done = true; }
        else if (d.act.startsWith('say:')) { answer = d.act.slice(4); if (answer === items[i].answer) right++; }
      });
    },
  };

  // Chapters add their own in src/widgets/<lecture>.js with CatsUI.register(name, make).
  window.CatsUI = { list, verdict, button, drawSets, mount, register: (name, make) => { if (W[name]) throw new Error('Widget name taken: ' + name); W[name] = make; } };
  document.addEventListener('DOMContentLoaded', () => {
    for (const root of document.querySelectorAll('[data-widget]')) {
      const make = W[root.dataset.widget];
      if (make) make(root, JSON.parse(root.dataset.config)); else console.error('Unknown widget', root.dataset.widget);
    }
  });
})();
