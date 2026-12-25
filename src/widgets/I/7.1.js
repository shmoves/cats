// Interactive parts of lecture 7.1. CatsLogic7_1 is pure and tested in test/7.1.test.mjs.
window.CatsLogic7_1 = (() => {
  /* ----- Layers of containers ----- */
  // A value is a number, or {t:'opt', v:null|[x]}, {t:'list', v:[...]}, {t:'pair', v:[x], tag}.
  const LAYERS = {
    opt: { name: 'Option', type: t => `Option ${t}`, fill: xs => [{ t: 'opt', v: [xs[0]] }, { t: 'opt', v: [xs[1]] }, { t: 'opt', v: null }] },
    list: { name: 'List', type: t => `List ${t}`, fill: xs => [{ t: 'list', v: [...xs] }, { t: 'list', v: [xs[1], xs[0]] }, { t: 'list', v: [] }] },
    pair: { name: 'String × –', type: t => `String × ${t}`, fill: xs => xs.map((x, i) => ({ t: 'pair', tag: ['a', 'b', 'c'][i], v: [x] })) },
  };
  const wrap = s => (/[ ]/.test(s) ? `(${s})` : s);
  const typeOf = layers => layers.reduceRight((t, l) => LAYERS[l].type(wrap(t)), 'Nat');
  const samples = layers => layers.reduceRight((xs, l) => LAYERS[l].fill(xs), [2, 3, 5]);
  const show = x => {
    if (typeof x === 'number') return String(x);
    if (x.t === 'opt') { const s = x.v && show(x.v[0]); return x.v ? `some ${/^some /.test(s) ? `(${s})` : s}` : 'none'; }
    if (x.t === 'list') return `[${x.v.map(show).join(', ')}]`;
    return `("${x.tag}", ${show(x.v[0])})`;
  };
  const map = f => x => ({ ...x, v: x.v && x.v.map(f) });
  const lift = (f, k) => (k ? map(lift(f, k - 1)) : f);
  const mapCode = k => (k === 0 ? 'sq' : k === 1 ? 'map sq' : `map (${mapCode(k - 1)})`);
  const numbers = x => (typeof x === 'number' ? 1 : (x.v ?? []).reduce((n, y) => n + numbers(y), 0));

  /* ----- Product of two small categories without loops ----- */
  const CATS = {
    dots: { name: 'Two points', objects: ['a', 'b'], arrows: [] },
    arrow: { name: 'One arrow', objects: ['a', 'b'], arrows: [['f', 'a', 'b']] },
    pair: { name: 'Two parallel arrows', objects: ['a', 'b'], arrows: [['f', 'a', 'b'], ['g', 'a', 'b']] },
    chain: { name: 'Triangle, h = g ∘ f', objects: ['a', 'b', 'c'], arrows: [['f', 'a', 'b'], ['g', 'b', 'c'], ['h', 'a', 'c']] },
  };
  const RENAME = { a: 'x', b: 'y', c: 'z', f: 'u', g: 'v', h: 'w' };
  const build = (c, ren) => {
    const r = n => (ren ? RENAME[n] : n);
    const objects = c.objects.map(r), loose = c.arrows.map(a => ({ name: r(a[0]), from: r(a[1]), to: r(a[2]) }));
    const ids = objects.map(o => ({ name: 'id ' + o, from: o, to: o, identity: true }));
    const table = c.name.startsWith('Triangle') ? { [`${r('g')} ${r('f')}`]: r('h') } : {};
    const arrows = [...ids, ...loose], get = n => arrows.find(a => a.name === n);
    const comp = (g, f) => (get(f).to !== get(g).from ? null : get(f).identity ? g : get(g).identity ? f : table[`${g} ${f}`]);
    return { name: ren ? c.name.replace(/\b[fgh]\b/g, r) : c.name, objects, arrows, get, comp };
  };
  const left = Object.fromEntries(Object.entries(CATS).map(([k, c]) => [k, build(c, false)]));
  const right = Object.fromEntries(Object.entries(CATS).map(([k, c]) => [k, build(c, true)]));
  const product = (C, D) => {
    const objects = C.objects.flatMap(a => D.objects.map(b => [a, b]));
    const arrows = C.arrows.flatMap(f => D.arrows.map(g => ({ f: f.name, g: g.name, from: [f.from, g.from], to: [f.to, g.to] })));
    const comp = (k, h) => (h.to.join() !== k.from.join() ? null : { f: C.comp(k.f, h.f), g: D.comp(k.g, h.g), from: h.from, to: k.to });
    return { objects, arrows, comp };
  };
  const routes = (C, D, f, g) => {
    const F = C.get(f), G = D.get(g);
    return { first: [[f, 'id ' + G.from], ['id ' + F.to, g]], second: [['id ' + F.from, g], [f, 'id ' + G.to]] };
  };

  /* ----- A square of functions on numbers, each n ↦ m·n + c ----- */
  const FUNS = { id: [1, 0, 'n'], p1: [1, 1, 'n + 1'], p2: [1, 2, 'n + 2'], x2: [2, 0, '2n'], zero: [0, 0, '0'] };
  const linComp = (g, f) => [g[0] * f[0], g[0] * f[1] + g[1]];
  const linText = ([m, c]) => (m === 0 ? String(c) : `${m === 1 ? '' : m}n${c ? ' + ' + c : ''}`);
  // top: move the first argument while the second is B. bottom: the same while it is B'.
  // west: move the second argument while the first is A. east: the same while it is A'.
  const square = s => {
    const F = k => FUNS[s[k]], one = linComp(F('east'), F('top')), two = linComp(F('bottom'), F('west'));
    return { one, two, same: one[0] === two[0] && one[1] === two[1], at: n => [F('top')[0] * n + F('top')[1], one[0] * n + one[1], F('west')[0] * n + F('west')[1], two[0] * n + two[1]] };
  };
  const countSquares = () => {
    const ks = Object.keys(FUNS);
    let all = 0, good = 0;
    for (const top of ks) for (const bottom of ks) for (const west of ks) for (const east of ks) { all++; good += square({ top, bottom, west, east }).same; }
    return { all, good };
  };

  /* ----- f × g from the universal property ----- */
  const A = ['1', '2'], B = ['T', 'F'], A2 = ['10', '20'], B2 = ['yes', 'no'];
  const points = [[0, 0], [0, 1], [1, 0], [1, 1]];
  const wanted = (f, g) => points.map(([a, b]) => [f[a], g[b]]);
  // m is a list of indices into points (used for A' × B' too), or null where nothing is chosen.
  const triangles = (f, g, m) => wanted(f, g).map(([x, y], i) => (m[i] === null ? null : { left: points[m[i]][0] === x, right: points[m[i]][1] === y }));
  const countM = (f, g) => {
    const r = { all: 0, left: 0, right: 0, both: 0 };
    for (const m of window.CatsLogic.functions(4, 4)) {
      const t = triangles(f, g, m), l = t.every(x => x.left), q = t.every(x => x.right);
      r.all++; r.left += l; r.right += q; r.both += l && q;
    }
    return r;
  };
  return { LAYERS, typeOf, samples, show, lift, mapCode, numbers, wrap, left, right, product, routes, FUNS, linComp, linText, square, countSquares, A, B, A2, B2, points, wanted, triangles, countM };
})();

(() => {
  if (!window.CatsUI) return;
  const L = window.CatsLogic7_1, { verdict, button, mount, register } = window.CatsUI;
  const esc = s => String(s).replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/"/g, '&quot;');
  const code = s => `<code>${esc(s)}</code>`;
  const marker = '<defs><marker id="mh" viewBox="0 0 10 10" refX="8" refY="5" markerWidth="8" markerHeight="8" markerUnits="userSpaceOnUse" orient="auto"><path d="M1,1 L9,5 L1,9" fill="none" stroke="context-stroke" stroke-width="1.5"/></marker></defs>';

  register('x7_1-layers', root => {
    let layers = ['opt', 'list'], k = 2, i = 0;
    const box = (x, depth = 0) => {
      if (typeof x === 'number') return `<b>${x}</b>`;
      const label = x.t === 'opt' ? (x.v ? 'some' : 'none') : x.t === 'list' ? (x.v.length ? 'list' : 'empty list') : `“${x.tag}”`;
      return `<span style="display:inline-flex;flex-wrap:wrap;gap:.4rem;align-items:center;border:2px solid var(--${depth % 2 ? 'set' : 'cat'});border-radius:8px;padding:.3rem .55rem;margin:.1rem"><small>${label}</small>${(x.v ?? []).map(y => box(y, depth + 1)).join('')}</span>`;
    };
    mount(root, () => {
      const n = layers.length, type = L.typeOf(layers), xs = L.samples(layers), x = xs[i], ok = k === n;
      const inside = L.typeOf(layers.slice(Math.min(k, n))), out = ok ? L.lift(v => v * v, k)(x) : null;
      let msg;
      if (ok) {
        const c = L.numbers(x);
        msg = `<b class="ok">It fits.</b> ${n} ${n === 1 ? 'layer' : 'layers'}, ${n} ${n === 1 ? 'map' : 'maps'}. Result: ${code(L.show(out))}. ${c ? `Only the ${c === 1 ? 'number has' : 'numbers have'} changed. All boxes are as they were.` : 'There is no number in this value, so nothing has changed. That is no error: an empty container of numbers becomes an empty container of numbers.'}`;
      } else if (k < n) msg = `<b class="no">Type error.</b> ${k ? `After ${k} ${k === 1 ? 'map' : 'maps'} you are inside ${k} ${k === 1 ? 'layer' : 'layers'}` : 'Without any map you are still outside'}, and what you find there has type ${code(inside)}. But ${code('sq')} wants a ${code('Nat')}. You need ${n - k} more.`;
      else msg = `<b class="no">Type error.</b> After ${n} ${n === 1 ? 'map' : 'maps'} you have reached the numbers. The next ${code('map')} would need a container, and a ${code('Nat')} is none.`;
      return `<h4>One map for each layer</h4>
<p>Build a composite functor, outermost layer first. Then square the numbers inside. Every ${code('map')} takes you through one layer.</p>
${layers.map((l, j) => `<div class="bar"><span>Layer ${j + 1}${j === 0 ? ' (outer)' : ''}:</span>${Object.entries(L.LAYERS).map(([key, v]) => button(v.name, key === l, `data-act="set:${j}:${key}"`)).join('')}</div>`).join('')}
<div class="bar">${button('Add an inner layer', null, `data-act="add"${n > 2 ? ' disabled' : ''}`)}${button('Remove the innermost layer', null, `data-act="drop"${n < 2 ? ' disabled' : ''}`)}${button('Another value', null, 'data-act="next"')}</div>
<p>The value ${code(L.show(x))} has type ${code(type)}:</p><p>${box(x)}</p>
<div class="bar"><span>Apply:</span>${[0, 1, 2, 3].map(j => button(L.mapCode(j), j === k, `data-act="k:${j}"`)).join('')}</div>
<div aria-live="polite"><p>${msg}</p>${ok ? `<p>${box(out)}</p>` : ''}</div>`;
    }, d => {
      const [a, b, c] = d.act.split(':');
      if (a === 'set') { layers[+b] = c; i = 0; }
      else if (a === 'add') { layers.push('opt'); i = 0; }
      else if (a === 'drop') { layers.pop(); i = 0; }
      else if (a === 'next') i = (i + 1) % L.samples(layers).length;
      else k = +b;
    });
  });

  register('x7_1-product', root => {
    let c = 'arrow', d = 'arrow', f = 'f', g = 'u';
    const nice = n => (n.startsWith('id ') ? `id<sub>${n.slice(3)}</sub>` : n);
    const pr = (p, q) => `(${nice(p)}, ${nice(q)})`;
    mount(root, () => {
      const C = L.left[c], D = L.right[d], P = L.product(C, D), F = C.get(f), G = D.get(g), r = L.routes(C, D, f, g);
      const X = 150, Y = 105, at = (a, b) => [C.objects.indexOf(a) * X, D.objects.indexOf(b) * Y];
      const draw = (p, q, cls) => {
        const A = C.get(p), B = D.get(q), [x1, y1] = at(A.from, B.from), [x2, y2] = at(A.to, B.to), l = Math.hypot(x2 - x1, y2 - y1), ux = (x2 - x1) / l, uy = (y2 - y1) / l;
        const mover = A.identity ? B : A, E = A.identity ? D : C, mates = E.arrows.filter(z => z.from === mover.from && z.to === mover.to), far = Math.abs(E.objects.indexOf(mover.to) - E.objects.indexOf(mover.from)) > 1;
        const bend = !A.identity && !B.identity ? (p === 'h' && q === 'w' ? 85 : 0) : far ? 62 : mates.length > 1 ? (mates.indexOf(mover) ? 30 : -30) : 0;
        const cx = (x1 + x2) / 2 + uy * bend, cy = (y1 + y2) / 2 - ux * bend;
        const cut = (x, y, k) => { const m = Math.hypot(cx - x, cy - y); return `${(x + (cx - x) / m * k).toFixed(1)},${(y + (cy - y) / m * k).toFixed(1)}`; };
        return `<g class="map ${cls}"><path d="M${cut(x1, y1, 25)} Q${cx.toFixed(1)},${cy.toFixed(1)} ${cut(x2, y2, 27)}" marker-end="url(#mh)"/></g>`;
      };
      const single = P.arrows.filter(a => C.get(a.f).identity !== D.get(a.g).identity && (C.get(a.f).identity || D.get(a.g).identity));
      const both = !F.identity && !G.identity, none = F.identity && G.identity;
      const cls = a => both && [...r.first].some(q => q.join() === [a.f, a.g].join()) ? 'a' : both && [...r.second].some(q => q.join() === [a.f, a.g].join()) ? 'c' : a.f === f && a.g === g ? 'hot' : '';
      const arrows = single.map(a => draw(a.f, a.g, cls(a))).join('') + (both ? draw(f, g, 'hot') : '');
      const dots = P.objects.map(([a, b]) => { const [x, y] = at(a, b), s = none && a === F.from && b === G.from; return `<g class="dot${s ? ' sel' : ''}"><circle cx="${x}" cy="${y}" r="22"/><text x="${x}" y="${y + 4.5}">(${a}, ${b})</text></g>`; }).join('');
      const w = (C.objects.length - 1) * X + 130, h = (D.objects.length - 1) * Y + 120;
      const nC = C.arrows.length, nD = D.arrows.length;
      const text = none ? `<b>${pr(f, g)}</b> is the identity of the object (${F.from}, ${G.from}). It is made of two identities.`
        : both ? `<b>${pr(f, g)}</b> moves both components at once: (${F.from}, ${G.from}) → (${F.to}, ${G.to}). It is equal to both ways round the square:</p><p><span class="hat-s">first C, then D:</span> ${pr(...r.first[1])} ∘ ${pr(...r.first[0])} = (${nice('id ' + F.to)} ∘ ${nice(f)}, ${nice(g)} ∘ ${nice('id ' + G.from)}) = ${pr(f, g)}</p><p><span class="ok">first D, then C:</span> ${pr(...r.second[1])} ∘ ${pr(...r.second[0])} = (${nice(f)} ∘ ${nice('id ' + F.from)}, ${nice('id ' + G.to)} ∘ ${nice(g)}) = ${pr(f, g)}`
        : `<b>${pr(f, g)}</b> moves only the ${F.identity ? 'second' : 'first'} component: (${F.from}, ${G.from}) → (${F.to}, ${G.to}). In the ${F.identity ? 'first' : 'second'} component it stays where it is, and staying is also an arrow, the identity.`;
      const pick = (E, cur, key) => E.arrows.map(a => button(nice(a.name), a.name === cur, `data-act="${key}:${a.name}"`)).join('');
      const sel = (side, cur, key) => Object.entries(side).map(([k, v]) => button(v.name, k === cur, `data-act="${key}:${k}"`)).join('');
      return `<h4>Multiply two categories</h4>
<p>Choose C (it runs from left to right) and D (it runs from top to bottom). Then choose one arrow from each.</p>
<div class="bar"><b>C:</b>${sel(L.left, c, 'C')}</div><div class="bar"><b>D:</b>${sel(L.right, d, 'D')}</div>
<div class="bar"><span>Arrow of C:</span>${pick(C, f, 'f')}</div><div class="bar"><span>Arrow of D:</span>${pick(D, g, 'g')}</div>
<svg viewBox="-65 -60 ${w} ${h}" style="max-width:${w * 1.15}px;margin:auto" role="img" aria-label="The product category as a grid. Selected arrow from (${F.from}, ${G.from}) to (${F.to}, ${G.to}).">${marker}${arrows}${dots}</svg>
<div aria-live="polite"><p>${text}</p></div>
<p>Objects: ${C.objects.length} · ${D.objects.length} = ${P.objects.length}. Arrows: ${nC} · ${nD} = ${P.arrows.length}, of which ${P.objects.length} ${P.objects.length === 1 ? 'is an identity' : 'are identities'}. Drawn are the ${single.length} that move exactly one component${both ? ', and the one you chose' : ''}. ${(nC - C.objects.length) * (nD - D.objects.length) ? `Arrows that move both components: ${(nC - C.objects.length) * (nD - D.objects.length)}.` : 'No arrow moves both components, because C or D has nothing but identities.'}</p>`;
    }, e => {
      const [k, v] = e.act.split(':');
      if (k === 'C') { c = v; f = L.left[c].arrows.at(-1).identity ? 'id a' : 'f'; }
      else if (k === 'D') { d = v; g = L.right[d].arrows.at(-1).identity ? 'id x' : 'u'; }
      else if (k === 'f') f = v; else g = v;
    });
  });

  register('x7_1-square', root => {
    const PRESETS = {
      'The two buttons': { top: 'p1', bottom: 'p1', west: 'x2', east: 'x2' },
      'Two adding buttons': { top: 'p1', bottom: 'p1', west: 'p2', east: 'p2' },
      'Buttons, repaired': { top: 'p1', bottom: 'p2', west: 'x2', east: 'x2' },
    };
    const SIDES = { top: 'top, first argument moves', bottom: 'bottom, first argument moves', west: 'left, second argument moves', east: 'right, second argument moves' };
    let s = { ...PRESETS['The two buttons'] };
    const total = L.countSquares();
    mount(root, () => {
      const q = L.square(s), T = k => 'n ↦ ' + L.FUNS[k][2], here = Object.keys(PRESETS).find(k => Object.keys(s).every(x => s[x] === PRESETS[k][x]));
      const node = (x, y, t) => `<text class="blob-label" x="${x}" y="${y + 5}" style="fill:var(--ink)">${t}</text>`;
      const arrow = (d, cls) => `<g class="map ${cls}"><path d="${d}" marker-end="url(#mh)"/></g>`;
      const lab = (x, y, t, a = 'middle') => `<text x="${x}" y="${y}" style="font:italic 15px var(--serif);fill:var(--ink);text-anchor:${a}">${t}</text>`;
      const svg = `<svg viewBox="0 0 460 230" style="max-width:30rem;margin:auto" role="img" aria-label="Square. Top ${T(s.top)}, right ${T(s.east)}, left ${T(s.west)}, bottom ${T(s.bottom)}">${marker}
${arrow('M145,40 L313,40', 'a')}${arrow('M345,60 L345,170', 'a')}${arrow('M112,60 L112,170', 'c')}${arrow('M150,192 L309,192', 'c')}${q.same ? arrow('M142,56 L316,176', 'hot') : ''}
${node(112, 40, 'F(A, B)')}${node(345, 40, 'F(A′, B)')}${node(112, 192, 'F(A, B′)')}${node(345, 192, 'F(A′, B′)')}
${lab(229, 28, T(s.top))}${lab(229, 218, T(s.bottom))}${lab(102, 120, T(s.west), 'end')}${lab(355, 120, T(s.east), 'start')}</svg>`;
      const rows = [0, 1, 2, 3, 4].map(n => { const [a, b, x, y] = q.at(n); return `<tr><td>${n}</td><td>${n} → ${a} → ${b}</td><td class="${b === y ? '' : 'clash'}">${n} → ${x} → ${y}</td></tr>`; }).join('');
      const luck = [0, 1, 2, 3, 4].filter(n => { const [, b, , y] = q.at(n); return b === y; });
      return `<h4>Does the square close?</h4>
<p>All four corners are the set of natural numbers. f moves the first argument (across), g moves the second (down). Choose a function for each side, or start from an example.</p>
<div class="bar">${Object.keys(PRESETS).map(k => button(k, k === here, `data-act="load:${k}"`)).join('')}</div>
${Object.entries(SIDES).map(([side, name]) => `<div class="bar"><span>${name}:</span>${Object.entries(L.FUNS).map(([k, v]) => button(v[2], s[side] === k, `data-act="${side}:${k}" aria-label="${name}: n to ${v[2]}"`)).join('')}</div>`).join('')}
${svg}
<div class="table"><table><tr><th>n</th><th>across, then down</th><th>down, then across</th></tr>${rows}</table></div>
<ul class="checks" aria-live="polite">
<li>${verdict(true, 'Functorial in the first argument, for each fixed second one. Top and bottom are two separate functors from “one arrow”, and any function will do for those.')}</li>
<li>${verdict(true, 'Functorial in the second argument, for each fixed first one, for the same reason.')}</li>
<li>${q.same ? verdict(true, `<b>Functorial in both together.</b> Both routes are n ↦ ${L.linText(q.one)}, so the diagonal F(f, g) can be that function.`) : verdict(false, `<b>Not functorial in both together.</b> Across first gives n ↦ ${L.linText(q.one)}, down first gives n ↦ ${L.linText(q.two)}. The one arrow (f, g) would have to go to both.${luck.length ? ` (They agree at n = ${luck.join(', ')}, but two functions are equal only if they agree everywhere.)` : ''}`)}</li></ul>
<p>With these five functions there are ${total.all} ways to fill the four sides. In ${total.good} of them the square closes.</p>`;
    }, d => { const [k, v] = d.act.split(':'); if (k === 'load') s = { ...PRESETS[v] }; else s[k] = v; });
  });

  register('x7_1-bimap', root => {
    let f = [1, 0], g = [0, 0], m = [null, null, null, null];
    const { A, B, A2, B2, points } = L, pair = (X, Y, [a, b]) => `(${X[a]}, ${Y[b]})`;
    mount(root, () => {
      const t = L.triangles(f, g, m), left = t.filter(Boolean).length, bad = t.filter(x => x && !(x.left && x.right)).length, done = left === 4 && !bad, n = L.countM(f, g);
      const row = (z, i) => {
        const [a, b] = z, r = t[i];
        return `<tr><td>${pair(A, B, z)}</td><td>${A[a]} ↦ <b>${A2[f[a]]}</b></td><td>${B[b]} ↦ <b>${B2[g[b]]}</b></td><td><div class="bar" style="margin:0">${points.map((w, j) => button(pair(A2, B2, w), m[i] === j, `data-act="m:${i}:${j}" aria-label="send ${pair(A, B, z)} to ${pair(A2, B2, w)}"`)).join('')}</div></td><td>${r ? `${verdict(r.left, 'left')} ${verdict(r.right, 'right')}` : 'choose'}</td></tr>`;
      };
      const flip = (X, Y, h, key) => X.map((x, i) => button(`${x} ↦ ${Y[h[i]]}`, null, `data-act="${key}:${i}"`)).join('');
      const msg = done ? `<b class="ok">Both squares commute at every point.</b> This m is f × g, and it is the only one. Read down the table: m(a, b) = (f(a), g(b)). Nobody put this formula in. The two squares forced it.`
        : left < 4 && !bad ? `${4 - left} of 4 points to go. The left square fixes the first part of m(z), the right one fixes the second.`
        : `${bad} of your choices ${bad === 1 ? 'breaks' : 'break'} a square. “Left” is the equation p′(m(z)) = f(p(z)), “right” is q′(m(z)) = g(q(z)).`;
      return `<h4>Build f × g from the two squares</h4>
<p>f and g are given; click a value to change it. Then choose m(z) for every point z of A × B so that both squares commute.</p>
<div class="bar"><span>f : A → A′</span>${flip(A, A2, f, 'f')}</div><div class="bar"><span>g : B → B′</span>${flip(B, B2, g, 'g')}</div>
<div class="table"><table><tr><th>z</th><th>f(p(z))</th><th>g(q(z))</th><th>your m(z)</th><th>squares</th></tr>${points.map(row).join('')}</table></div>
<p aria-live="polite">${msg}</p>
<div class="table"><table><tr><th>All functions A × B → A′ × B′</th><th>Left square commutes</th><th>Right square commutes</th><th>Both commute</th></tr><tr><td>${n.all}</td><td>${n.left}</td><td>${n.right}</td><td><b>${n.both}</b></td></tr></table></div>
<div class="bar">${button('Clear m', null, 'data-act="clear"')}</div>`;
    }, d => {
      const [k, i, j] = d.act.split(':');
      if (k === 'm') m[+i] = m[+i] === +j ? null : +j;
      else if (k === 'f') f[+i] = 1 - f[+i];
      else if (k === 'g') g[+i] = 1 - g[+i];
      else m = [null, null, null, null];
    });
  });
})();
