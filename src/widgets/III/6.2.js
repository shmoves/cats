// Lecture III 6.2. CatsLogic6_2 is pure and tested in test/III/6.2.test.mjs; the rest draws it.
window.CatsLogic6_2 = (() => {
  /* ---------- Round trips ---------- */
  // Two towns, 0 = Ash and 1 = Birch. Between them: no road, a road from Ash to Birch, or a road both ways.
  const TOWN = ['Ash', 'Birch'];
  const FERRIES = { red: [1, 0], blue: [1, 0], green: [0, 1], white: [0, 0], grey: [1, 1] };   // [dock, landing place]
  const reach = (road, x, y) => x === y || road === 'both' || (road === 'one' && x < y);
  // A journey is described by its ferry, because there is at most one way along the road.
  const journeys = (road, on, c, d) => on.filter(k => reach(road, c, FERRIES[k][0]) && reach(road, FERRIES[k][1], d));
  const route = (k, c, d) => [c !== FERRIES[k][0] ? 'road' : '', k, FERRIES[k][1] !== d ? 'road' : ''].filter(Boolean).join(' + ');
  // The wedge condition compares both in P(Ash, Birch), if there is a road from Ash to Birch.
  const fits = (road, x, y) => road === 'none' || x === y;
  // The naive condition carries x from P(Ash, Ash) to P(Birch, Birch). It needs roads in both directions.
  const naive = (road, x, y) => road !== 'both' || x === y;
  const families = (road, on) => {
    const A = journeys(road, on, 0, 0), B = journeys(road, on, 1, 1), all = A.flatMap(x => B.map(y => [x, y]));
    return { A, B, all, end: all.filter(([x, y]) => fits(road, x, y)), naive: all.filter(([x, y]) => naive(road, x, y)) };
  };

  /* ---------- The centre of a monoid ---------- */
  // Elements are functions on 0, 1, …, given as arrays. The product m·x is "m after x".
  const after = (m, x) => x.map(i => m[i]);
  const mod4 = f => [0, 1, 2, 3].map(i => (((f(i) % 4) + 4) % 4));
  const MONOIDS = {
    'functions Bool → Bool': { id: [0, 1], not: [1, 0], 'to false': [0, 0], 'to true': [1, 1] },
    'three things in a row': { id: [0, 1, 2], 'swap 1 2': [1, 0, 2], 'swap 2 3': [0, 2, 1], 'swap 1 3': [2, 1, 0], turn: [1, 2, 0], 'turn back': [2, 0, 1] },
    'symmetries of a square': { id: mod4(i => i), r: mod4(i => i + 1), 'r²': mod4(i => i + 2), 'r³': mod4(i => i + 3), h: mod4(i => 1 - i), v: mod4(i => 3 - i), d: mod4(i => -i), e: mod4(i => 2 - i) },
    'quarter turns only': { id: mod4(i => i), r: mod4(i => i + 1), 'r²': mod4(i => i + 2), 'r³': mod4(i => i + 3) },
  };
  const nameOf = (M, x) => Object.keys(M).find(n => M[n].join() === x.join());
  const times = (M, m, x) => nameOf(M, after(M[m], M[x]));
  const breaks = (M, x) => Object.keys(M).filter(m => times(M, m, x) !== times(M, x, m));
  const centre = M => Object.keys(M).filter(x => !breaks(M, x).length);
  // The naive condition for one object: f·x·g = x for all f and g.
  const still = M => Object.keys(M).filter(x => Object.keys(M).every(f => Object.keys(M).every(g => times(M, times(M, f, x), g) === x)));

  /* ---------- The hexagon ---------- */
  // a has the elements 1, 2 and b has x, y, z. f : a → b and h : b → a are arrays of indices.
  const A = ['1', '2'], B = ['x', 'y', 'z'];
  const comp = (g, f) => f.map(i => g[i]);
  const power = (k, n) => (n === 0 ? k.map((_, i) => i) : comp(k, power(k, n - 1)));
  // Each family is a rule for functions k from a set to itself. `size` is 2 for a and 3 for b.
  const FAMILIES = {
    zero: { name: 'k ↦ id', at: k => power(k, 0) },
    once: { name: 'k ↦ k', at: k => k },
    twice: { name: 'k ↦ k ∘ k', at: k => power(k, 2) },
    thrice: { name: 'k ↦ k ∘ k ∘ k', at: k => power(k, 3) },
    mixed: { name: 'k at a, k ∘ k at b', at: k => power(k, k.length === 2 ? 1 : 2) },
    first: { name: 'everything to k(first element)', at: k => k.map(() => k[0]) },
  };
  const hexagon = (family, f, h) => {
    const at = FAMILIES[family].at, hf = comp(h, f), fh = comp(f, h), ka = at(hf), kb = at(fh), left = comp(f, ka), right = comp(kb, f);
    return { hf, fh, ka, kb, left, right, ok: left.join() === right.join() };
  };
  const functions = (n, m) => (n === 0 ? [[]] : functions(n - 1, m).flatMap(f => Array.from({ length: m }, (_, i) => [...f, i])));
  const failures = family => functions(2, 3).flatMap(f => functions(3, 2).map(h => [f, h])).filter(([f, h]) => !hexagon(family, f, h).ok);

  return { TOWN, FERRIES, reach, journeys, route, fits, naive, families, MONOIDS, times, breaks, centre, still, A, B, comp, FAMILIES, hexagon, functions, failures };
})();

(() => {
  if (!window.CatsUI) return;
  const L = window.CatsLogic6_2, { verdict, button, drawSets, mount, register } = window.CatsUI;
  const plural = (n, one, many) => `${n} ${n === 1 ? one : many}`;

  register('x6_2-rounds', root => {
    let road = 'one', on = ['red', 'blue', 'green'], pick = ['red', 'blue'];
    const roads = { none: 'no road', one: 'Ash → Birch', both: 'both ways' };
    const colour = { red: 'var(--bad)', blue: 'var(--cat)', green: 'var(--good)', white: 'var(--ink)', grey: 'var(--soft)' };
    const shape = { red: ['M312,74 Q215,8 118,74', 215, 36], blue: ['M312,84 Q215,50 118,84', 215, 60], green: ['M118,114 Q215,152 312,114', 215, 150], white: ['M72,84 C10,30 10,166 72,112', 30, 60], grey: ['M358,112 C420,166 420,30 358,84', 400, 60] };
    const text = (x, y, s, style) => `<text x="${x}" y="${y}" style="font:${style};text-anchor:middle">${s}</text>`;
    const map = () => `<svg viewBox="0 0 430 170" style="max-width:27rem" role="img" aria-label="Map with Ash on the left and Birch on the right. Road: ${roads[road]}. Ferries running: ${on.length ? on.join(', ') : 'none'}."><defs><marker id="m62" viewBox="0 0 10 10" refX="8" refY="5" markerWidth="8" markerHeight="8" markerUnits="userSpaceOnUse" orient="auto-start-reverse"><path d="M1,1 L9,5 L1,9" fill="none" stroke="context-stroke" stroke-width="1.5"/></marker></defs>
${road === 'none' ? '' : `<path d="M124,99 L306,99" marker-end="url(#m62)"${road === 'both' ? ' marker-start="url(#m62)"' : ''} style="fill:none;stroke:var(--soft);stroke-width:5"/>${text(215, 93, 'road', '13px var(--sans);fill:var(--soft)')}`}
${on.map(k => `<path d="${shape[k][0]}" marker-end="url(#m62)" style="fill:none;stroke:${colour[k]};stroke-width:2.2;stroke-dasharray:7 4"/>${text(shape[k][1], shape[k][2], k, `600 13px var(--sans);fill:${colour[k]}`)}`).join('')}
${text(94, 104, 'Ash', '600 18px var(--sans);fill:var(--ink)')}${text(335, 104, 'Birch', '600 18px var(--sans);fill:var(--ink)')}</svg>`;
    mount(root, () => {
      const F = L.families(road, on), [x, y] = pick, ok = L.fits(road, x, y), have = F.all.some(p => p[0] === x && p[1] === y);
      const grid = F.all.length ? `<div class="table"><table class="grid-table"><tr><th></th>${F.B.map(k => `<th scope="col">${L.route(k, 1, 1)}</th>`).join('')}</tr>${F.A.map(a => `<tr><th scope="row">${L.route(a, 0, 0)}</th>${F.B.map(b => { const good = L.fits(road, a, b); return `<td class="${good ? '' : 'clash'}">${button(good ? '✓' : '✗', a === x && b === y, `data-act="pick:${a}:${b}" aria-label="${L.route(a, 0, 0)} at Ash and ${L.route(b, 1, 1)} at Birch: ${good ? 'they fit' : 'they do not fit'}"`)}</td>`; }).join('')}</tr>`).join('')}</table></div>`
        : `<p>${!F.A.length && !F.B.length ? 'Neither town has a round trip.' : `${F.A.length ? 'Birch' : 'Ash'} has no round trip.`} A family needs one for <b>each</b> town, so there is none.</p>`;
      let why = '';
      if (have) {
        const a1 = L.route(x, 0, 0), b1 = L.route(y, 1, 1);
        why = road === 'none' ? `<li>${verdict(true, `(${a1}, ${b1}): there is no road, so nothing is compared.`)}</li>`
          : `<li>At Ash <b>${a1}</b>, then the road: <b>${L.route(x, 0, 1)}</b>.</li><li>At Birch <b>${b1}</b>, with the road in front: <b>${L.route(y, 0, 1)}</b>.</li><li>${verdict(ok, ok ? 'The same journey from Ash to Birch. This family is in the end.' : 'Two different journeys from Ash to Birch. This family is crossed out.')}</li>`;
      }
      const note = road === 'none' ? 'Without a road there are only identities, so the end is the whole product.'
        : road === 'one' ? 'With a road in one direction, the condition with two opposite arrows never applies. It crosses out nothing.'
        : 'Driving there and back counts as staying. With a road both ways, both conditions cross out the same families.';
      return `<h4>Round trips: from the product to the end</h4>
<p>Choose the road and the ferries. Then click a cell: it is a family, one round trip from Ash (row) and one from Birch (column).</p>
<div class="bar"><b>Road</b> ${Object.entries(roads).map(([k, n]) => button(n, k === road, `data-act="road:${k}"`)).join('')}</div>
<div class="bar"><b>Ferries</b> ${Object.keys(L.FERRIES).map(k => button(k, on.includes(k), `data-act="ferry:${k}"`)).join('')}</div>
<div class="cols"><div>${map()}</div><div>${grid}</div></div>
<ul class="checks" aria-live="polite">${why}
<li><b>Product:</b> ${F.A.length} · ${F.B.length} = ${F.all.length}. <b>End</b> (wedge condition): ${F.end.length}. Condition with two opposite arrows: ${F.naive.length}.</li>
<li>${note}</li></ul>`;
    }, e => {
      const [a, v, w] = (e.act ?? '').split(':');
      if (a === 'road') road = v;
      else if (a === 'ferry') on = Object.keys(L.FERRIES).filter(k => (k === v ? !on.includes(k) : on.includes(k)));
      else if (a === 'pick') pick = [v, w];
      else return false;
      const all = L.families(road, on).all;
      if (all.length && !all.some(p => p.join() === pick.join())) pick = all[0];
    });
  });

  register('x6_2-centre', root => {
    let which = 'symmetries of a square', x = 'r';
    const about = {
      'functions Bool → Bool': 'The four functions from {false, true} to itself.',
      'three things in a row': 'The six ways to rearrange three things. “swap 1 2” exchanges the first two places, “turn” moves every thing one place on.',
      'symmetries of a square': 'r is a quarter turn, r² a half turn. h exchanges left and right, v top and bottom, and d and e flip the square over its two diagonals.',
      'quarter turns only': 'The same turns as in the square, without the flips.',
    };
    mount(root, () => {
      const M = L.MONOIDS[which], names = Object.keys(M), bad = L.breaks(M, x), c = L.centre(M);
      const rows = names.map(m => { const l = L.times(M, m, x), r = L.times(M, x, m); return `<tr><th scope="row">${m}</th><td>${l}</td><td>${r}</td><td class="${l === r ? '' : 'clash'}">${l === r ? '<span class="ok">✓</span>' : '✗ different'}</td></tr>`; }).join('');
      return `<h4>One object: who gets along with everybody?</h4>
<div class="bar"><b>Monoid</b> ${Object.keys(L.MONOIDS).map(n => button(n, n === which, `data-act="which:${n}"`)).join('')}</div>
<p>${about[which]} A family has one entry x, because there is one object. There is one condition for each arrow f.</p>
<div class="bar"><b>x is</b> ${names.map(n => button(n, n === x, `data-act="x:${n}"`)).join('')}</div>
<div class="table"><table><tr><th scope="col">f</th><th scope="col">f ∘ x</th><th scope="col">x ∘ f</th><th scope="col">same?</th></tr>${rows}</table></div>
<ul class="checks" aria-live="polite"><li>${verdict(!bad.length, bad.length ? `${x} is not in the end. It fails at ${bad.join(', ')}.` : `${x} commutes with every arrow, so it is in the end.`)}</li>
<li>Product: ${plural(names.length, 'element', 'elements')}. End: ${plural(c.length, 'element', 'elements')}, {${c.join(', ')}}.${c.length === names.length ? ' The order of composition never matters here, so nothing is crossed out.' : ''}</li></ul>`;
    }, e => {
      const [a, v] = (e.act ?? '').split(':');
      if (a === 'which') { which = v; if (!L.MONOIDS[v][x]) x = 'id'; } else if (a === 'x') x = v; else return false;
    });
  });

  register('x6_2-hexagon', root => {
    let family = 'twice', f = [0, 1], h = [1, 0, 0];
    const show = (g, from, to) => from.map((n, i) => `${n} ↦ ${to[g[i]]}`).join(', ');
    const { A, B } = L;
    mount(root, () => {
      const r = L.hexagon(family, f, h), bad = L.failures(family), name = L.FAMILIES[family].name;
      const arrows = [...f.map((t, i) => ({ from: [0, i], to: [1, t], cls: 'a' })), ...h.map((t, i) => ({ from: [1, i], to: [2, t], cls: 'b' }))];
      return `<h4>Round the hexagon</h4>
<p>P and Q are both the hom-functor. The set a has the elements 1, 2, and b has x, y, z. Choose a rule α for functions k from a set to itself, and click the values of f and h to change them.</p>
<div class="bar"><b>α</b> ${Object.entries(L.FAMILIES).map(([k, v]) => button(v.name, k === family, `data-act="family:${k}"`)).join('')}</div>
<div class="bar"><b>f : a → b</b> ${f.map((t, i) => button(`${A[i]} ↦ ${B[t]}`, null, `data-act="f:${i}" aria-label="f sends ${A[i]} to ${B[t]}, change it"`)).join('')} <b>h : b → a</b> ${h.map((t, i) => button(`${B[i]} ↦ ${A[t]}`, null, `data-act="h:${i}" aria-label="h sends ${B[i]} to ${A[t]}, change it"`)).join('')}</div>
${drawSets([{ name: 'a', items: A }, { name: 'b', items: B }, { name: 'a', items: A }], arrows, () => false, null)}
<div class="table"><table><tr><th></th><th scope="col">through a</th><th scope="col">through b</th></tr>
<tr><th scope="row">1. close h with f</th><td>h ∘ f: ${show(r.hf, A, A)}</td><td>f ∘ h: ${show(r.fh, B, B)}</td></tr>
<tr><th scope="row">2. apply α</th><td>${show(r.ka, A, A)}</td><td>${show(r.kb, B, B)}</td></tr>
<tr><th scope="row">3. add f</th><td class="${r.ok ? '' : 'clash'}">f behind: ${show(r.left, A, B)}</td><td class="${r.ok ? '' : 'clash'}">f in front: ${show(r.right, A, B)}</td></tr></table></div>
<ul class="checks" aria-live="polite"><li>${verdict(r.ok, r.ok ? 'Both ways end in the same function a → b.' : 'The two ways end in different functions a → b.')}</li>
<li>${verdict(!bad.length, bad.length ? `“${name}” is not dinatural: of the 72 choices of f and h, ${bad.length} break the hexagon.${r.ok ? ` One of them: f with ${show(bad[0][0], A, B)} and h with ${show(bad[0][1], B, A)}.` : ''}` : `“${name}” passes for all 72 choices of f and h.${family === 'once' ? ' It is the identity transformation, which is even natural.' : ' But it does not come from a natural transformation.'}`)}</li></ul>`;
    }, e => {
      const [a, v] = (e.act ?? '').split(':');
      if (a === 'family') family = v;
      else if (a === 'f') f = f.map((t, i) => (i === +v ? (t + 1) % 3 : t));
      else if (a === 'h') h = h.map((t, i) => (i === +v ? 1 - t : t));
      else return false;
    });
  });
})();
