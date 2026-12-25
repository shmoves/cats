// Interactive parts of lecture 6.1. CatsLogic6_1 is pure and tested in test/6.1.test.mjs.
window.CatsLogic6_1 = (() => {
  const base = window.CatsLogic;
  // Source categories use a, b, c and f, g, h, k; targets use X, Y, Z and p, q, r, t, so the two sides never share a name.
  const SHAPES = {
    one: { name: 'One point', objects: [['a', 0, 0]], arrows: [], table: {} },
    dots: { name: 'Two points, no arrows', objects: [['a', 0, 0], ['b', 1.6, 0]], arrows: [], table: {} },
    arrow: { name: 'One arrow', objects: [['a', 0, 0], ['b', 1.6, 0]], arrows: [['f', 'a', 'b']], table: {} },
    pair: { name: 'Two parallel arrows', objects: [['a', 0, 0], ['b', 1.6, 0]], arrows: [['f', 'a', 'b'], ['g', 'a', 'b']], table: {} },
    iso: { name: 'A pair of inverses', objects: [['a', 0, 0], ['b', 1.6, 0]], arrows: [['f', 'a', 'b'], ['g', 'b', 'a']], table: { 'g f': 'ida', 'f g': 'idb' } },
    retract: { name: 'f ∘ g = id, but g ∘ f = h', objects: [['a', 0, 0], ['b', 1.6, 0]], arrows: [['f', 'a', 'b'], ['g', 'b', 'a'], ['h', 'a', 'a']], table: { 'f g': 'idb', 'g f': 'h', 'h h': 'h', 'h g': 'g', 'f h': 'f' } },
    span: { name: 'Two arrows out of c', objects: [['a', 0, 1], ['b', 2, 1], ['c', 1, 0]], arrows: [['f', 'c', 'a'], ['g', 'c', 'b']], table: {} },
    triangle: { name: 'Triangle, h = g ∘ f', objects: [['a', 0, 1], ['b', 1, 0], ['c', 2, 1]], arrows: [['f', 'a', 'b'], ['g', 'b', 'c'], ['h', 'a', 'c']], table: { 'g f': 'h' } },
    extra: { name: 'Triangle and an extra arrow', objects: [['a', 0, 1], ['b', 1, 0], ['c', 2, 1]], arrows: [['f', 'a', 'b'], ['g', 'b', 'c'], ['h', 'a', 'c'], ['k', 'a', 'c']], table: { 'g f': 'h' } },
    z2: { name: 'Loop, f ∘ f = id', objects: [['a', 0, 0]], arrows: [['f', 'a', 'a']], table: { 'f f': 'ida' } },
    idem: { name: 'Loop, f ∘ f = f', objects: [['a', 0, 0]], arrows: [['f', 'a', 'a']], table: { 'f f': 'f' } },
  };
  const NAMES = { a: 'X', b: 'Y', c: 'Z', f: 'p', g: 'q', h: 'r', k: 't', ida: 'idX', idb: 'idY', idc: 'idZ' };
  const NICE = { ...Object.fromEntries(Object.values(SHAPES).map(s => [s.name, s.name.replace(/\b([abcfghk])\b/g, m => NAMES[m])])) };
  const build = shape => ({ ...shape, ...base.category(shape) });
  const source = Object.fromEntries(Object.entries(SHAPES).map(([k, s]) => [k, build(s)]));
  const target = Object.fromEntries(Object.entries(SHAPES).map(([k, s]) => [k, build({
    name: NICE[s.name],
    objects: s.objects.map(([n, x, y]) => [NAMES[n], x, y]),
    arrows: s.arrows.map(a => a.map(n => NAMES[n])),
    table: Object.fromEntries(Object.entries(s.table).map(([k2, v]) => [k2.split(' ').map(n => NAMES[n]).join(' '), NAMES[v]])),
  })]));
  // build() spreads the shape first, so C.arrows includes the identities and C.objects keeps the coordinates.

  const hom = (C, x, y) => C.arrows.filter(a => a.from === x && a.to === y).map(a => a.name);
  const fits = (C, D, F, n) => { const a = C.get(n), k = D.get(F.arr[n]); return k.from === F.obj[a.from] && k.to === F.obj[a.to]; };

  function check(C, D, F) {
    const types = C.arrows.filter(a => !fits(C, D, F, a.name)).map(a => a.name);
    const ids = C.objects.map(o => o[0]).filter(o => F.arr['id' + o] !== 'id' + F.obj[o]);
    const comps = [];
    if (!types.length) for (const g of C.arrows) for (const f of C.arrows) {
      if (f.to !== g.from) continue;
      const gf = C.comp(g.name, f.name), whole = F.arr[gf], parts = D.comp(F.arr[g.name], F.arr[f.name]);
      comps.push({ g: g.name, f: f.name, gf, whole, parts, ok: whole === parts, plain: !g.identity && !f.identity });
    }
    return { types, ids, comps, bad: comps.filter(c => !c.ok), lawful: !types.length && !ids.length && comps.every(c => c.ok) };
  }

  function* product(lists) {
    if (!lists.length) { yield []; return; }
    for (const x of lists[0]) for (const rest of product(lists.slice(1))) yield [x, ...rest];
  }
  // Every assignment in which each arrow lands between the right objects, laws or no laws.
  function* typed(C, D) {
    const os = C.objects.map(o => o[0]), as = C.arrows;
    for (const im of product(os.map(() => D.objects.map(o => o[0])))) {
      const obj = Object.fromEntries(os.map((o, i) => [o, im[i]]));
      for (const ar of product(as.map(a => hom(D, obj[a.from], obj[a.to])))) yield { obj, arr: Object.fromEntries(as.map((a, i) => [a.name, ar[i]])) };
    }
  }
  const functors = (C, D) => [...typed(C, D)].filter(F => check(C, D, F).lawful);
  function census(C, D) {
    const per = new Map();
    let all = 0, lawful = 0;
    for (const F of typed(C, D)) {
      all++;
      if (!check(C, D, F).lawful) continue;
      lawful++;
      const key = Object.values(F.obj).join();
      per.set(key, (per.get(key) ?? 0) + 1);
    }
    return { all, lawful, objectMaps: D.objects.length ** C.objects.length, extend: per.size, several: [...per.values()].filter(n => n > 1).length };
  }

  // For a lawful F. Each property comes with a witness when it fails.
  function props(C, D, F) {
    const os = C.objects.map(o => o[0]), homs = [];
    let clash = null, gap = null, merge = null;
    for (const x of os) for (const y of os) {
      const from = hom(C, x, y), to = hom(D, F.obj[x], F.obj[y]), im = from.map(n => F.arr[n]);
      const i = from.findIndex((_, k) => im.indexOf(im[k]) < k), miss = to.find(k => !im.includes(k));
      if (i >= 0) clash ??= { x, y, p: from[im.indexOf(im[i])], q: from[i], both: im[i] };
      if (miss) gap ??= { x, y, k: miss };
      homs.push({ x, y, from, to, im, injective: i < 0, surjective: !miss });
    }
    os.forEach((x, i) => { const j = os.findIndex(y => F.obj[y] === F.obj[x]); if (j < i) merge ??= [os[j], x]; });
    const missed = D.objects.map(o => o[0]).filter(o => !os.some(x => F.obj[x] === o));
    return { homs, merge, missed, clash, gap, injObj: !merge, surjObj: !missed.length, faithful: !clash, full: !gap };
  }

  // Smallest functors with a wanted combination of the four properties.
  let pool = null;
  function find(want) {
    if (!pool) {
      pool = [];
      for (const [i, C] of Object.entries(source)) for (const [j, D] of Object.entries(target)) for (const F of functors(C, D)) {
        const p = props(C, D, F);
        pool.push({ c: i, d: j, F, key: [p.injObj, p.surjObj, p.faithful, p.full].map(Number).join(''), size: C.arrows.length + D.arrows.length });
      }
      pool.sort((a, b) => a.size - b.size);
    }
    const seen = new Set(), key = want.map(Number).join('');
    return pool.filter(e => { const k = e.c + '>' + e.d; return e.key === key && !seen.has(k) && seen.add(k); });
  }

  /* ----- The lecture's fmap for Maybe / Option, with other choices for its two cases ----- */
  // null is `none`; { v } is `some v`.
  const FUNS = {
    toNat: { from: 'Bool', to: 'Nat', fn: b => (b ? 1 : 0), text: 'toNat (false ↦ 0, true ↦ 1)' },
    succ: { from: 'Nat', to: 'Nat', fn: n => n + 1, text: 'succ (n ↦ n + 1)' },
    isEven: { from: 'Nat', to: 'Bool', fn: n => n % 2 === 0, text: 'isEven' },
    not: { from: 'Bool', to: 'Bool', fn: b => !b, text: 'not' },
  };
  const NONE = { none: () => null, zero: (_A, B) => (B === 'Nat' ? { v: 0 } : null), sly: (A, B) => (B === 'Nat' && A !== 'Nat' ? { v: 0 } : null) };
  const SOME = { apply: (fn, x) => ({ v: fn(x) }), drop: () => null };
  const VALUES = { Bool: [null, { v: false }, { v: true }], Nat: [null, { v: 0 }, { v: 3 }] };
  const CHAINS = [['succ', 'toNat'], ['isEven', 'toNat'], ['succ', 'succ'], ['toNat', 'isEven'], ['toNat', 'not']];
  const fmap = (rule, A, B, fn) => m => (m ? SOME[rule.some](fn, m.v) : NONE[rule.none](A, B));
  const show = m => (m ? `some ${m.v}` : 'none');
  function optionRows(rule, chain) {
    if (!chain) return Object.entries(VALUES).flatMap(([T, vs]) => vs.map(m => { const out = fmap(rule, T, T, x => x)(m); return { T, m: show(m), left: show(out), right: show(m), ok: show(out) === show(m) }; }));
    const [g, f] = chain.map(n => FUNS[n]);
    return VALUES[f.from].map(m => {
      const mid = fmap(rule, f.from, f.to, f.fn)(m), right = show(fmap(rule, g.from, g.to, g.fn)(mid)), left = show(fmap(rule, f.from, g.to, x => g.fn(f.fn(x)))(m));
      return { T: f.from, m: show(m), left, mid: show(mid), right, ok: left === right };
    });
  }
  return { source, target, check, typed, functors, census, props, find, hom, fits, FUNS, NONE, SOME, CHAINS, optionRows };
})();

(() => {
  if (!window.CatsUI) return;
  const L = window.CatsLogic6_1, { verdict, button, mount, register } = window.CatsUI;
  const id = n => (n.startsWith('id') ? `id<sub>${n.slice(2)}</sub>` : n);
  const plainId = n => (n.startsWith('id') ? `id ${n.slice(2)}` : n);
  const set = xs => (xs.length ? `{${xs.map(id).join(', ')}}` : '∅');

  // Draws a small category. under: text below an object. image: names drawn in blue. hot: one emphasised arrow or object.
  function drawCat(C, { label, under = {}, image = [], hot = null, clickable = false }) {
    const U = 105, pos = Object.fromEntries(C.objects.map(([n, x, y]) => [n, [x * U, y * U]])), loose = C.arrows.filter(a => !a.identity);
    let s = '';
    for (const a of loose) {
      const [x1, y1] = pos[a.from], [x2, y2] = pos[a.to];
      const cls = `map${image.includes(a.name) ? ' b' : ''}${hot === a.name ? ' hot' : ''}`;
      const attrs = clickable ? ` role="button" tabindex="0" aria-pressed="${hot === a.name}" aria-label="arrow ${a.name} from ${a.from} to ${a.to}" data-arrow="${a.name}"` : '';
      let d, tx, ty;
      if (a.from === a.to) { d = `M${x1 - 10},${y1 - 14} C${x1 - 48},${y1 - 78} ${x1 + 48},${y1 - 78} ${x1 + 11},${y1 - 17}`; tx = x1; ty = y1 - 68; }
      else {
        const mates = loose.filter(b => [b.from, b.to].sort().join() === [a.from, a.to].sort().join());
        const i = mates.indexOf(a), anti = mates.length > 1 && mates.some(b => b.from !== a.from);
        const bend = mates.length === 1 ? 0 : anti ? 26 : i ? -26 : 26, l = Math.hypot(x2 - x1, y2 - y1), nx = (y2 - y1) / l, ny = -(x2 - x1) / l;
        const cx = (x1 + x2) / 2 + nx * bend * 1.5, cy = (y1 + y2) / 2 + ny * bend * 1.5;
        const cut = (x, y, r) => { const m = Math.hypot(cx - x, cy - y); return `${(x + (cx - x) / m * r).toFixed(1)},${(y + (cy - y) / m * r).toFixed(1)}`; };
        d = `M${cut(x1, y1, 19)} Q${cx.toFixed(1)},${cy.toFixed(1)} ${cut(x2, y2, 21)}`;
        // A single horizontal arrow at the bottom of a triangle carries its label below, away from the apex.
        const side = bend ? Math.sign(bend) : 1;
        tx = (x1 + x2) / 2 + nx * (bend * .75 + side * 14); ty = (y1 + y2) / 2 + ny * (bend * .75 + side * 14) + 5;
      }
      s += `<g class="${cls}"${attrs}>${clickable ? `<path class="hit" d="${d}"/>` : ''}<path d="${d}" marker-end="url(#mh)"/><text x="${tx.toFixed(1)}" y="${ty.toFixed(1)}">${a.name}</text></g>`;
    }
    for (const [n, [x, y]] of Object.entries(pos)) s += `<g class="dot${hot === 'id' + n ? ' sel' : ''}"><circle cx="${x}" cy="${y}" r="16"/><text x="${x}" y="${y + 5}">${n}</text></g>${under[n] ? `<text class="blob-label" x="${x}" y="${y + 36}">${under[n]}</text>` : ''}`;
    const xs = Object.values(pos).map(p => p[0]), ys = Object.values(pos).map(p => p[1]), mx = (Math.min(...xs) + Math.max(...xs)) / 2;
    const w = 320, y0 = Math.min(...ys) - 95, h = Math.max(...ys) + 50 - y0;
    return `<figure style="margin:0"><figcaption style="text-align:center"><b>${label}</b></figcaption><svg viewBox="${mx - w / 2} ${y0} ${w} ${h}" style="max-width:24rem;margin:auto"><defs><marker id="mh" viewBox="0 0 10 10" refX="8" refY="5" markerWidth="8" markerHeight="8" markerUnits="userSpaceOnUse" orient="auto"><path d="M1,1 L9,5 L1,9" fill="none" stroke="context-stroke" stroke-width="1.5"/></marker></defs>${s}</svg></figure>`;
  }
  const under = F => { const u = {}; for (const [a, x] of Object.entries(F.obj)) u[x] = (u[x] ? u[x] + ', ' : '') + 'F' + a; return u; };
  const image = F => [...new Set(Object.values(F.arr))];
  const pictures = (C, D, F, hot, clickable) => `<div class="cols" style="grid-template-columns:repeat(auto-fit,minmax(15rem,1fr))">${drawCat(C, { label: 'C', hot, clickable })}${drawCat(D, { label: 'D', under: under(F), image: image(F), hot: hot && F.arr[hot] })}</div>`;

  const propLines = p => [
    verdict(p.injObj, p.injObj ? 'Injective on objects: no two objects are merged.' : `Not injective on objects: ${p.merge[0]} and ${p.merge[1]} go to the same object.`),
    verdict(p.surjObj, p.surjObj ? 'Surjective on objects: every object of D is hit.' : `Not surjective on objects: ${p.missed.join(', ')} ${p.missed.length > 1 ? 'are' : 'is'} not hit.`),
    verdict(p.faithful, p.faithful ? 'Faithful: within each hom-set, different arrows stay different.' : `Not faithful: ${id(p.clash.p)} and ${id(p.clash.q)}, both ${p.clash.x} → ${p.clash.y}, go to the same arrow ${id(p.clash.both)}.`),
    verdict(p.full, p.full ? 'Full: for any two objects of C, every arrow of D between their images is F of an arrow between them.' : `Not full: ${id(p.gap.k)} runs from F${p.gap.x} to F${p.gap.y}, but it is not F of any arrow ${p.gap.x} → ${p.gap.y}.`),
  ].map(l => `<li>${l}</li>`).join('');

  const PRESETS = {
    'A working functor': ['triangle', 'extra', { a: 'X', b: 'Y', c: 'Z' }, { f: 'p', g: 'q', h: 'r' }],
    'Right types, wrong arrow': ['triangle', 'extra', { a: 'X', b: 'Y', c: 'Z' }, { f: 'p', g: 'q', h: 't' }],
    'Types do not fit': ['triangle', 'extra', { a: 'X', b: 'Y', c: 'Z' }, { f: 'q', g: 'q', h: 'r' }],
    'Only the identity law fails': ['one', 'idem', { a: 'X' }, { ida: 'p' }],
    'Only the composition law fails': ['z2', 'idem', { a: 'X' }, { f: 'p' }],
    'Black hole': ['extra', 'triangle', { a: 'Z', b: 'Z', c: 'Z' }, { f: 'idZ', g: 'idZ', h: 'idZ', k: 'idZ' }],
  };

  register('x6_1-lab', root => {
    let c, d, C, D, F, hot = null, which = null, counted = false;
    const fresh = () => { C = L.source[c]; D = L.target[d]; F = L.functors(C, D)[0]; hot = null; which = null; counted = false; };
    const load = n => {
      const [i, j, obj, arr] = PRESETS[n];
      c = i; d = j; fresh(); which = n;
      F = { obj: { ...obj }, arr: { ...Object.fromEntries(Object.entries(obj).map(([a, x]) => ['id' + a, 'id' + x])), ...arr } };
      hot = Object.keys(arr).at(-1);
    };
    load('A working functor');
    const options = (pairs, now) => pairs.map(([v, t]) => `<option value="${v}"${v === now ? ' selected' : ''}>${t}</option>`).join('');
    const draw = mount(root, () => {
      const r = L.check(C, D, F), one = r.bad.find(b => b.plain) ?? r.bad[0], plain = r.comps.filter(x => x.plain);
      const eq = x => `F(${id(x.g)} ∘ ${id(x.f)}) = F(${id(x.gf)}) = ${id(x.whole)}, and F(${id(x.g)}) ∘ F(${id(x.f)}) = ${id(F.arr[x.g])} ∘ ${id(F.arr[x.f])} = ${id(x.parts)}`;
      const lines = [];
      const t = C.get(r.types[0] ?? 'ida');
      lines.push(verdict(!r.types.length, r.types.length
        ? `<b>Types.</b> ${id(t.name)} goes from ${t.from} to ${t.to}, so its image must go from F${t.from} = ${F.obj[t.from]} to F${t.to} = ${F.obj[t.to]}. But ${id(F.arr[t.name])} goes from ${D.get(F.arr[t.name]).from} to ${D.get(F.arr[t.name]).to}.${L.hom(D, F.obj[t.from], F.obj[t.to]).length ? '' : ` D has no arrow ${F.obj[t.from]} → ${F.obj[t.to]} at all, so this choice of objects cannot be completed to a functor.`}`
        : '<b>Types.</b> Every arrow lands between the images of its two ends.'));
      lines.push(verdict(!r.ids.length, r.ids.length
        ? `<b>Identity law.</b> F(id<sub>${r.ids[0]}</sub>) is ${id(F.arr['id' + r.ids[0]])}, but it has to be ${id('id' + F.obj[r.ids[0]])}.`
        : '<b>Identity law.</b> Every identity goes to the identity of the image.'));
      if (r.types.length) lines.push('<span class="no">?</span> <b>Composition law.</b> Cannot be tested yet: arrows that do not fit may not even compose.');
      else lines.push(verdict(!r.bad.length, r.bad.length ? `<b>Composition law.</b> ${eq(one)}. These differ.`
        : `<b>Composition law.</b> ${plain.length ? plain.map(eq).join('. ') + '. They agree.' : 'C has no composites except those with identities, and those are fine.'}`));
      const p = r.lawful && L.props(C, D, F), constant = r.lawful && new Set(Object.values(F.arr)).size === 1;
      const n = counted && L.census(C, D);
      const rows = C.arrows.map(a => { const good = L.fits(C, D, F, a.name); return `<tr><td>${id(a.name)} : ${a.from} → ${a.to}</td><td><select data-pick="${a.name}" aria-label="image of the arrow ${plainId(a.name)}">${options(D.arrows.map(k => [k.name, `${plainId(k.name)} : ${k.from} → ${k.to}`]), F.arr[a.name])}</select></td><td><span class="${good ? 'ok' : 'no'}">${good ? '✓' : '✗'}</span> needs ${F.obj[a.from]} → ${F.obj[a.to]}</td></tr>`; }).join('');
      return `<h4>Functor lab: map C into D</h4>
<p>Choose where each object and each arrow of C goes. The laws are checked as you go. Click an arrow in C to see its image in D. Arrows of D that are hit are blue. Identities are in the list but not in the pictures.</p>
<div class="bar">${Object.keys(PRESETS).map(k => button(k, k === which, `data-act="load:${k}"`)).join('')}</div>
<div class="bar"><label>C: <select data-pick="C">${options(Object.entries(L.source).map(([k, x]) => [k, x.name]), c)}</select></label><label>D: <select data-pick="D">${options(Object.entries(L.target).map(([k, x]) => [k, x.name]), d)}</select></label></div>
${pictures(C, D, F, hot, true)}
${hot ? `<p>Selected: F(${id(hot)}) = ${id(F.arr[hot])}${!hot.startsWith('id') && F.arr[hot].startsWith('id') && L.fits(C, D, F, hot) ? `, the identity. The arrow has shrunk to the point ${F.arr[hot].slice(2)}.` : '.'}</p>` : ''}
<div class="table"><table><tr><th>In C</th><th>goes to</th><th></th></tr>${C.objects.map(([o]) => `<tr><td>${o}</td><td><select data-pick="obj:${o}" aria-label="image of the object ${o}">${options(D.objects.map(([x]) => [x, x]), F.obj[o])}</select></td><td></td></tr>`).join('')}${rows}</table></div>
<ul class="checks" aria-live="polite">${lines.map(l => `<li>${l}</li>`).join('')}<li><b>${r.lawful ? `So this is a functor${constant ? ', and a constant one: a single object and its identity are all that is left' : ''}.` : 'So this is not a functor.'}</b></li>${p ? propLines(p) : ''}</ul>
<div class="bar">${button('Next functor C → D', null, 'data-act="next"')}${button(n ? 'Hide the count' : 'Count them all', null, 'data-act="count"')}</div>
${n ? `<p>Number of ways to map the objects: ${n.objectMaps}. Of these, ${n.extend} can be completed to a functor, and ${n.several} of them in more than one way. Counting every choice for the arrows (identities too) in which the types fit gives ${n.all}. The laws hold for ${n.lawful} of those. ${n.all === n.lawful ? 'Here the types already force the laws.' : 'So fitting types are not enough.'}</p>` : ''}`;
    }, s => {
      if (s.arrow) return void (hot = s.arrow);
      if (s.act === 'count') return void (counted = !counted);
      if (s.act === 'next') {
        const all = L.functors(C, D), key = G => JSON.stringify([Object.entries(G.obj), C.arrows.map(a => G.arr[a.name])]);
        F = structuredClone(all[(all.findIndex(G => key(G) === key(F)) + 1) % all.length]); which = null; return;
      }
      if (s.act) return load(s.act.slice(5));
      return false;
    });
    root.addEventListener('change', e => {
      const k = e.target.dataset.pick, v = e.target.value;
      if (!k) return;
      if (k === 'C') { c = v; fresh(); }
      else if (k === 'D') { d = v; fresh(); }
      else {
        which = null;
        if (k.startsWith('obj:')) { const o = k.slice(4); F.obj[o] = v; F.arr['id' + o] = 'id' + v; }
        else { F.arr[k] = v; hot = k; }
      }
      draw();
    });
  });

  register('x6_1-order', root => {
    const names = ['Injective on objects', 'Surjective on objects', 'Faithful', 'Full'];
    let want = [false, true, true, true], i = 0;
    mount(root, () => {
      const found = L.find(want), e = found[i % found.length], C = L.source[e.c], D = L.target[e.d], p = L.props(C, D, e.F);
      return `<h4>Order a functor</h4>
<p>Switch each property on or off. The machine looks for the smallest functor with exactly that combination.</p>
<div class="bar">${names.map((n, k) => button(`${n}: ${want[k] ? 'yes' : 'no'}`, want[k], `data-act="flip:${k}"`)).join('')}</div>
${pictures(C, D, e.F, null, false)}
<ul class="checks" aria-live="polite">${propLines(p)}</ul>
<div class="table"><table><tr><th>Hom-set of C</th><th></th><th>Hom-set of D</th><th>This function is</th></tr>${p.homs.map(h => `<tr><td>C(${h.x}, ${h.y}) = ${set(h.from)}</td><td>${h.from.length ? h.from.map((n, k) => `${id(n)} ↦ ${id(h.im[k])}`).join(', ') : 'nothing to map'}</td><td>D(${e.F.obj[h.x]}, ${e.F.obj[h.y]}) = ${set(h.to)}</td><td class="${h.injective && h.surjective ? '' : 'clash'}">${h.injective ? 'injective' : 'not injective'}, ${h.surjective ? 'surjective' : 'not surjective'}</td></tr>`).join('')}</table></div>
<div class="bar">${found.length > 1 ? button(`Another example (${i % found.length + 1} of ${found.length})`, null, 'data-act="more"') : ''}</div>`;
    }, s => {
      if (s.act === 'more') i++;
      else { const k = +s.act.slice(5); want[k] = !want[k]; i = 0; }
    });
  });

  register('x6_1-maybe', root => {
    const noneText = { none: 'none', zero: 'some 0 if B is Nat, else none', sly: 'some 0 if B is Nat and A is not, else none' };
    const someText = { apply: 'some (f x)', drop: 'none' };
    const why = {
      'none apply': 'This is the definition from the lecture. No test fails, and the Lean code below proves that none ever will.',
      'none drop': 'This is the homework question. Composition survives, because both sides always end in none. But “do nothing” has become “throw the value away”, so identities are not preserved.',
      'zero apply': 'This is the “just zero” suggestion from the lecture. It fails even the identity law: at the type Nat, mapping the identity over none invents a 0.',
      'zero drop': 'Two bad ideas do not cancel. A 0 is invented for none, and real values are lost.',
      'sly apply': 'The most instructive one. The invented 0 is avoided whenever A = B, so the identity law holds. But a detour through Nat picks up a 0 that the direct route does not see, or that the next function then changes. One law does not give you the other.',
      'sly drop': 'Dropping the value breaks the identity law, and the invented 0 breaks composition.',
    };
    let rule = { none: 'none', some: 'apply' }, at = 'id';
    const chains = L.CHAINS.map(x => x.join(' ∘ '));
    mount(root, () => {
      const bad = rows => rows.filter(r => !r.ok).length, ids = L.optionRows(rule), comp = L.CHAINS.map(x => L.optionRows(rule, x));
      const k = chains.indexOf(at), rows = k < 0 ? ids : comp[k], [g, f] = k < 0 ? [] : L.CHAINS[k];
      const idBad = bad(ids), firstBad = comp.findIndex(bad);
      return `<h4>Rewrite fmap for Option</h4>
<p>Pick an answer for each of the two cases, then test the laws. All six combinations have the right type, once we allow asking which types A and B are.</p>
<div class="bar"><code>map f none =</code>${Object.entries(noneText).map(([n, t]) => button(t, rule.none === n, `data-act="none:${n}"`)).join('')}</div>
<div class="bar"><code>map f (some x) =</code>${Object.entries(someText).map(([n, t]) => button(t, rule.some === n, `data-act="some:${n}"`)).join('')}</div>
<ul class="checks" aria-live="polite">
<li>${verdict(!idBad, idBad ? 'Identity law fails: map id changes some values.' : 'Identity law: no counterexample at Bool or Nat.')}</li>
<li>${verdict(firstBad < 0, firstBad < 0 ? `Composition law: no counterexample in ${L.CHAINS.length} pairs of functions.` : `Composition law fails, for example for ${chains[firstBad]}.`)}</li></ul>
<p>${why[`${rule.none} ${rule.some}`]}</p>
<div class="bar">Show the test for ${button('id', at === 'id', 'data-act="at:id"')}${chains.map(n => button(n, at === n, `data-act="at:${n}"`)).join('')}</div>
${k < 0 ? '' : `<p>g is ${L.FUNS[g].text}, from ${L.FUNS[g].from} to ${L.FUNS[g].to}. f is ${L.FUNS[f].text}, from ${L.FUNS[f].from} to ${L.FUNS[f].to}.</p>`}
<div class="table"><table>${k < 0 ? '<tr><th>v</th><th>type</th><th>map id v</th><th>should be v</th></tr>' : '<tr><th>v</th><th>map f v</th><th>map g (map f v)</th><th>map (g ∘ f) v</th></tr>'}${rows.map(r => `<tr><td>${r.m}</td><td>${k < 0 ? 'Option ' + r.T : r.mid}</td><td class="${r.ok ? '' : 'clash'}">${k < 0 ? r.left : r.right}</td><td class="${r.ok ? '' : 'clash'}">${k < 0 ? r.right : r.left}</td></tr>`).join('')}</table></div>`;
    }, s => {
      const [k, v] = s.act.split(/:(.*)/);
      if (k === 'at') at = v; else rule[k] = v;
    });
  });
})();
