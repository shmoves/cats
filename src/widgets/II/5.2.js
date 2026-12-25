// Lecture II 5.2. CatsLogic5_2 is pure and tested in test/II/5.2.test.mjs; the rest draws it.
window.CatsLogic5_2 = (() => {
  /* ---------- One staircase, read in two directions ---------- */
  const up = (n, k) => Math.ceil(n / k), down = (n, k) => Math.floor(n / k);
  // r may be null: then no value of R would do.
  const PAIRS = {
    'Rolls and coins': { l: d => 3 * up(d, 4), r: c => 4 * down(c, 3), L: '3 · ⌈d/4⌉', R: '4 · ⌊c/3⌋' },
    'Double, halve down': { l: d => 2 * d, r: c => down(c, 2), L: '2d', R: '⌊c/2⌋' },
    'Halve up, double': { l: d => up(d, 2), r: c => 2 * c, L: '⌈d/2⌉', R: '2c' },
    'Rounding the wrong way': { l: d => 3 * up(d, 4), r: c => 4 * up(c, 3), L: '3 · ⌈d/4⌉', R: '4 · ⌈c/3⌉' },
    'A price with a fee': { l: d => 2 * d + 1, r: c => (c < 1 ? null : down(c - 1, 2)), L: '2d + 1', R: '⌊(c − 1)/2⌋, from c = 1 on' },
  };
  const ask = (p, d, c) => { const rc = p.r(c), left = p.l(d) <= c, right = rc !== null && d <= rc; return { ld: p.l(d), rc, left, right, agree: left === right }; };
  const trips = (p, d, c) => {
    const ld = p.l(d), rld = p.r(ld), rc = p.r(c), lrc = rc === null ? null : p.l(rc);
    return { ld, rld, rc, lrc, unit: rld !== null && d <= rld, counit: lrc !== null && lrc <= c };
  };
  const clashes = (p, n = 40) => { const out = []; for (let c = 0; c <= n; c++) for (let d = 0; d <= n; d++) if (!ask(p, d, c).agree) out.push([d, c]); return out; };

  /* ---------- Wrap and unwrap ---------- */
  // Values of Option T are { v } or null. The default of X is 0; the default of Option T is null.
  const ETA = { some: { name: 'x ↦ some x', at: x => ({ v: x }) }, none: { name: 'x ↦ none', at: () => null } };
  const EPS = { default: { name: 'some x ↦ x, none ↦ default', at: (m, dflt) => (m ? m.v : dflt) }, flat: { name: 'everything ↦ default', at: (_m, dflt) => dflt } };
  const mapO = (f, m) => (m ? { v: f(m.v) } : null);
  const show = m => (m === null ? 'none' : typeof m === 'object' ? `some ${typeof m.v === 'object' ? (m.v === null ? 'none' : `(${show(m.v)})`) : m.v}` : String(m));
  const LEFT = [{ v: 'a' }, { v: 'b' }, null], RIGHT = [0, 1, 2];
  const leftTriangle = (eta, eps, m) => { const mid = mapO(ETA[eta].at, m), end = EPS[eps].at(mid, null); return { start: show(m), mid: show(mid), end: show(end), ok: show(end) === show(m) }; };
  const rightTriangle = (eta, eps, x) => { const mid = ETA[eta].at(x), end = EPS[eps].at(mid, 0); return { start: show(x), mid: show(mid), end: show(end), ok: end === x }; };

  /* ---------- Translating between the hom-sets ---------- */
  // f = [value at some a, value at some b]; none always goes to 0.
  const swap12 = x => [0, 2, 1][x];
  const H = { same: { name: 'nothing', at: x => x }, swap: { name: 'swap 1 and 2', at: swap12 }, drop: { name: '2 ↦ 0', at: x => (x === 2 ? 0 : x) } };
  const K = { ab: { name: 'p ↦ a, q ↦ b', at: [0, 1] }, ba: { name: 'p ↦ b, q ↦ a', at: [1, 0] }, aa: { name: 'p ↦ a, q ↦ a', at: [0, 0] } };
  // set: is the source the set {a, b} (and not {p, q})? The two twisted rules treat one single object in a special way.
  const RULES = {
    phi: { name: 'φ: restrict to some', at: f => [...f] },
    right: { name: 'restrict, then swap 1 and 2', at: f => f.map(swap12) },
    left: { name: 'swap a and b, then restrict', at: (f, set) => (set ? [f[1], f[0]] : [...f]) },
  };
  const target = (rule, h, f) => { const change = H[h].at, first = RULES[rule].at(f.map(change), true), after = RULES[rule].at(f, true).map(change); return { first, after, ok: first.join() === after.join() }; };
  const source = (rule, k, f) => { const w = K[k].at, first = RULES[rule].at(w.map(i => f[i]), false), g = RULES[rule].at(f, true), after = w.map(i => g[i]); return { first, after, ok: first.join() === after.join() }; };
  const allF = [0, 1, 2].flatMap(x => [0, 1, 2].map(y => [x, y]));
  const bijective = rule => new Set(allF.map(f => RULES[rule].at(f, true).join())).size === allF.length;
  const breaks = rule => ({
    target: allF.flatMap(f => Object.keys(H).filter(h => !target(rule, h, f).ok).map(h => [h, f])),
    source: allF.flatMap(f => Object.keys(K).filter(k => !source(rule, k, f).ok).map(k => [k, f])),
  });

  return { PAIRS, ask, trips, clashes, ETA, EPS, LEFT, RIGHT, leftTriangle, rightTriangle, show, H, K, RULES, target, source, allF, bijective, breaks };
})();

(() => {
  if (!window.CatsUI) return;
  const L = window.CatsLogic5_2, { verdict, button, mount, register } = window.CatsUI;

  register('x5_2-shop', root => {
    const D = 12, C = 10, U = 26, X = 44, Y = 12;
    let which = 'Rolls and coins', d = 5, c = 7;
    const x = i => X + i * U, y = i => Y + (D - i) * U;
    mount(root, () => {
      const p = L.PAIRS[which], q = L.ask(p, d, c), t = L.trips(p, d, c), bad = L.clashes(p);
      let s = '';
      for (let i = 0; i <= C; i++) for (let j = 0; j <= D; j++) {
        const a = L.ask(p, j, i), fill = a.agree ? (a.left ? 'var(--cat-bg)' : 'var(--bg)') : 'var(--warn-bg)';
        s += `<rect data-cell="${j},${i}" x="${x(i)}" y="${y(j)}" width="${U}" height="${U}" style="fill:${fill};stroke:var(--line);cursor:pointer"/>`;
        if (a.right) s += `<circle cx="${x(i) + U / 2}" cy="${y(j) + U / 2}" r="3.5" style="fill:var(--${a.agree ? 'cat' : 'bad'});pointer-events:none"/>`;
      }
      const small = 'style="font:12px var(--sans);fill:var(--soft);text-anchor:middle"', mark = (i, j, l) => `<rect x="${x(i) + 2}" y="${y(j) + 2}" width="${U - 4}" height="${U - 4}" rx="5" style="fill:var(--panel);stroke:var(--ink);stroke-width:1.6;pointer-events:none"/><text x="${x(i) + U / 2}" y="${y(j) + U / 2 + 5}" style="font:600 14px var(--sans);fill:var(--ink);text-anchor:middle;pointer-events:none">${l}</text>`;
      for (let i = 0; i <= C; i++) s += `<text x="${x(i) + U / 2}" y="${y(0) + U + 15}" ${small}>${i}</text>`;
      for (let j = 0; j <= D; j++) s += `<text x="${X - 11}" y="${y(j) + U / 2 + 4}" ${small}>${j}</text>`;
      s += `<text x="${x(C / 2) + U / 2}" y="${y(0) + U + 32}" class="blob-label">c</text><text x="10" y="${y(D / 2) + U / 2 + 4}" class="blob-label">d</text>`;
      s += `<rect x="${x(0)}" y="${y(d)}" width="${U * (C + 1)}" height="${U}" style="fill:none;stroke:var(--soft);stroke-width:2;pointer-events:none"/><rect x="${x(c)}" y="${y(D)}" width="${U}" height="${U * (D + 1)}" style="fill:none;stroke:var(--soft);stroke-width:2;pointer-events:none"/>`;
      const both = q.ld === c && q.rc === d;
      if (q.ld <= C) s += mark(q.ld, d, both ? 'LR' : 'L');
      if (!both && q.rc !== null && q.rc <= D) s += mark(c, q.rc, 'R');
      const step = (k, v, max) => `<span><b>${k}</b> ${button('−', null, `data-act="${k}-" aria-label="make ${k} smaller"${v === 0 ? ' disabled' : ''}`)} ${v} ${button('+', null, `data-act="${k}+" aria-label="make ${k} larger"${v === max ? ' disabled' : ''}`)}</span>`;
      const yes = b => (b ? 'yes' : 'no');
      const none = '<b>There is no value of R here.</b>';
      const verdictAll = !bad.length ? '<b>All cells agree.</b> The coloured area and the dots are the same staircase, so L is left adjoint to R.'
        : which === 'A price with a fee' ? '' : `<b>${verdictText(bad)}</b>`;
      return `<h4>One staircase, two readings</h4>
<p>A cell is coloured if L(d) ≤ c. It has a dot if d ≤ R(c). Choose a cell with the buttons, or click it.</p>
<div class="bar">${Object.keys(L.PAIRS).map(n => button(n, n === which, `data-act="load:${n}"`)).join('')}</div>
<p>L(d) = ${p.L} &nbsp; and &nbsp; R(c) = ${p.R}</p>
<div class="bar">${step('d', d, D)} ${step('c', c, C)}</div>
<div class="cols"><svg viewBox="0 0 ${X + U * (C + 1) + 6} ${Y + U * (D + 1) + 40}" style="max-width:23rem" role="img" aria-label="Grid of all d from 0 to ${D} and c from 0 to ${C}. The chosen cell is d = ${d}, c = ${c}.">${s}</svg>
<ul class="checks" aria-live="polite">
<li><b>Asked on the left:</b> L(${d}) = ${q.ld}. Is ${q.ld} ≤ ${c}? ${yes(q.left)}.</li>
<li><b>Asked on the right:</b> ${q.rc === null ? `No d at all has L(d) ≤ ${c}, so there is no largest one. ${none}` : `R(${c}) = ${q.rc}. Is ${d} ≤ ${q.rc}? ${yes(q.right)}.`}</li>
<li>${q.rc === null ? verdict(false, 'The second question cannot be asked.') : verdict(q.agree, q.agree ? 'Same answer.' : 'Different answers.')}</li>
<li><b>Row ${d}:</b> the first coloured cell is at c = ${q.ld}${q.ld > C ? ', outside the picture' : ''}. That is L(${d}).</li>
<li><b>Column ${c}:</b> ${q.rc === null ? 'no coloured cell.' : bad.length && !columnOk(p, c, q.rc) ? `R(${c}) = ${q.rc}, but that is not the highest coloured cell.` : `the highest coloured cell is at d = ${q.rc}${q.rc > D ? ', outside the picture' : ''}. That is R(${c}).`}</li>
<li>${t.rld === null ? '' : verdict(t.unit, `Round trip from d: ${d} → ${t.ld} → ${t.rld}. ${t.unit ? (t.rld === d ? `Back at ${d} exactly.` : `Not back at ${d}, but above it: ${d} ≤ ${t.rld}.`) : `${d} ≤ ${t.rld} is false.`}`)}</li>
<li>${t.rc === null ? verdict(false, `Round trip from c: it cannot start, because R(${c}) does not exist.`) : verdict(t.counit, `Round trip from c: ${c} → ${t.rc} → ${t.lrc}. ${t.counit ? (t.lrc === c ? `Back at ${c} exactly.` : `Not back at ${c}, but below it: ${t.lrc} ≤ ${c}.`) : `${t.lrc} ≤ ${c} is false, so this trip ends too high.`}`)}</li></ul></div>
<p>${which === 'A price with a fee' ? 'From c = 1 on, everything agrees. At c = 0 the column is empty: nothing is that cheap. One missing value is enough, so <b>this L has no right adjoint</b> on the natural numbers.' : verdictAll}</p>`;
    }, e => {
      if (e.cell) { [d, c] = e.cell.split(',').map(Number); return; }
      if (!e.act) return false;
      if (e.act.startsWith('load:')) which = e.act.slice(5);
      else { const v = e.act[1] === '+' ? 1 : -1; if (e.act[0] === 'd') d = Math.min(D, Math.max(0, d + v)); else c = Math.min(C, Math.max(0, c + v)); }
    });
    function verdictText(bad) { return `The two questions disagree in some cells, for example at d = ${bad[0][0]}, c = ${bad[0][1]}. So this R is not a right adjoint of L.`; }
    function columnOk(p, i, r) { return p.l(r) <= i && p.l(r + 1) > i; }
  });

  register('x5_2-triangles', root => {
    let eta = 'some', eps = 'default', i = 0, j = 1;
    const path = (r, one, two) => `<div class="table"><table><tr><th>start</th><th>${one}</th><th>${two}</th><th></th></tr><tr><td>${r.start}</td><td>${r.mid}</td><td>${r.end}</td><td>${r.ok ? '<span class="ok">✓ unchanged</span>' : '<span class="no">✗ changed</span>'}</td></tr></table></div>`;
    const why = {
      'some,default': 'Wrapping keeps the value, unwrapping finds it again. <b>Both triangles hold for every start, so this pair is an adjunction.</b>',
      'none,default': 'The unit throws the value away. Unwrapping is fine, but there is nothing left to find.',
      'some,flat': 'The unit keeps the value, and the counit does not look at it.',
      'none,flat': 'Both steps lose the value.',
    };
    mount(root, () => {
      const l = L.leftTriangle(eta, eps, L.LEFT[i]), r = L.rightTriangle(eta, eps, L.RIGHT[j]);
      const allL = L.LEFT.every(m => L.leftTriangle(eta, eps, m).ok), allR = L.RIGHT.every(x => L.rightTriangle(eta, eps, x).ok);
      return `<h4>Introduce a layer, then remove one</h4>
<p>Here A = {a, b}, and X = {0, 1, 2} with default 0. Choose a unit and a counit. All four combinations have the right types and are natural.</p>
<div class="bar"><b>η</b> ${Object.entries(L.ETA).map(([k, v]) => button(v.name, k === eta, `data-act="eta:${k}"`)).join('')}</div>
<div class="bar"><b>ε</b> ${Object.entries(L.EPS).map(([k, v]) => button(v.name, k === eps, `data-act="eps:${k}"`)).join('')}</div>
<p><b>Left triangle</b>, starting in L A = Option A:</p>
<div class="bar">${L.LEFT.map((m, k) => button(L.show(m), k === i, `data-act="i:${k}"`)).join('')}</div>
${path(l, 'after L η: map η inside', 'after ε at L A: remove the outer layer, default none')}
<p><b>Right triangle</b>, starting in R X = X:</p>
<div class="bar">${L.RIGHT.map((m, k) => button(m, k === j, `data-act="j:${k}"`)).join('')}</div>
${path(r, 'after η at R X: wrap', 'after R ε: unwrap, default 0')}
<ul class="checks" aria-live="polite"><li>${verdict(allL, allL ? 'Left triangle: unchanged for every start.' : `Left triangle: it changes ${L.LEFT.filter(m => !L.leftTriangle(eta, eps, m).ok).map(L.show).join(' and ')}.`)}</li>
<li>${verdict(allR, allR ? 'Right triangle: unchanged for every start.' : `Right triangle: it changes ${L.RIGHT.filter(x => !L.rightTriangle(eta, eps, x).ok).join(' and ')}.`)}</li>
<li>${why[`${eta},${eps}`]}</li></ul>`;
    }, e => {
      const [k, v] = (e.act ?? '').split(':');
      if (k === 'eta') eta = v; else if (k === 'eps') eps = v; else if (k === 'i') i = +v; else if (k === 'j') j = +v; else return false;
    });
  });

  register('x5_2-translate', root => {
    let rule = 'phi', f = [1, 2], h = 'drop', k = 'ab';
    const rows = ['some a', 'some b'];
    mount(root, () => {
      const g = L.RULES[rule].at(f, true), t = L.target(rule, h, f), s = L.source(rule, k, f), b = L.breaks(rule);
      const line = (names, r, one, two) => `<div class="table"><table><tr><th></th>${names.map(n => `<th>${n}</th>`).join('')}</tr><tr><td>${one}</td>${r.first.map((v, i) => `<td class="${v === r.after[i] ? '' : 'clash'}">${v}</td>`).join('')}</tr><tr><td>${two}</td>${r.after.map((v, i) => `<td class="${v === r.first[i] ? '' : 'clash'}">${v}</td>`).join('')}</tr></table></div>`;
      const why = { phi: 'This rule never looks at which set it is working on. No choice of f, h and k breaks a square.',
        right: 'This rule treats the numbers 1 and 2 of one particular X in a special way. An h that treats them differently reveals it.',
        left: 'This rule treats the elements a and b of one particular A in a special way. A k that comes from another set reveals it.' }[rule];
      const found = b.target.length || b.source.length;
      return `<h4>Translate, and change the ends</h4>
<p>A = {a, b}, and X = {0, 1, 2} with default 0. Build an arrow f : Option A → X. The default <code>none</code> must go to 0, otherwise f is not an arrow of <b>C</b>.</p>
<div class="table"><table class="grid-table"><tr><th>f</th>${[0, 1, 2].map(v => `<th scope="col">${v}</th>`).join('')}</tr><tr><th scope="row">none</th>${[0, 1, 2].map(v => `<td>${button(v ? '' : '●', !v, `data-cell="n,${v}" disabled aria-label="none goes to ${v}"`)}</td>`).join('')}</tr>${rows.map((n, i) => `<tr><th scope="row">${n}</th>${[0, 1, 2].map(v => `<td>${button(f[i] === v ? '●' : '', f[i] === v, `data-cell="${i},${v}" aria-label="${n} goes to ${v}"`)}</td>`).join('')}</tr>`).join('')}</table></div>
<div class="bar"><b>Rule for translating</b> ${Object.entries(L.RULES).map(([n, r]) => button(r.name, n === rule, `data-act="rule:${n}"`)).join('')}</div>
<p>Translated: a function A → X with a ↦ ${g[0]} and b ↦ ${g[1]}. ${verdict(true, `This rule is a one-to-one matching of the ${L.allF.length} arrows f with the ${L.allF.length} functions A → X.`)}</p>
<div class="bar"><b>Change the target by h</b> ${Object.entries(L.H).map(([n, v]) => button(v.name, n === h, `data-act="h:${n}"`)).join('')}</div>
${line(['a', 'b'], t, 'h first, then translate', 'translate first, then h')}
<div class="bar"><b>Change the source by k</b> ${Object.entries(L.K).map(([n, v]) => button(v.name, n === k, `data-act="k:${n}"`)).join('')}</div>
${line(['p', 'q'], s, 'L k first, then translate', 'translate first, then k')}
<ul class="checks" aria-live="polite"><li>${verdict(t.ok, t.ok ? 'Target: both orders agree for this f and h.' : 'Target: the orders disagree. The rule is not natural in c.')}</li>
<li>${verdict(s.ok, s.ok ? 'Source: both orders agree for this f and k.' : 'Source: the orders disagree. The rule is not natural in d.')}</li>
<li>${why} ${found && t.ok && s.ok ? 'You have not found a broken square yet.' : ''}</li></ul>`;
    }, e => {
      if (e.cell) { const [i, v] = e.cell.split(','); if (i === 'n') return false; f[+i] = +v; return; }
      const [a, v] = (e.act ?? '').split(':');
      if (a === 'rule') rule = v; else if (a === 'h') h = v; else if (a === 'k') k = v; else return false;
    });
  });
})();
