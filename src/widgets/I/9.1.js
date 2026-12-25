// Lecture 9.1. CatsLogic9_1 is pure and tested in test/9.1.test.mjs; the rest draws it.
window.CatsLogic9_1 = (() => {
  const { functions } = window.CatsLogic;

  /* ---------- One naturality square in Set, element by element ---------- */
  // F, G: the two rows. Ff and Gf are arrays of indices, as are the components a and b.
  const PEOPLE = ['Ana', 'Ben', 'Cem'], CITIES = ['Oslo', 'Bergen', 'Graz', 'Linz'], TEAMS = ['Red', 'Blue'], LANDS = ['Norway', 'Austria'];
  const SQUARES = {
    'Everybody in a different city': { FA: PEOPLE, FB: CITIES, GA: TEAMS, GB: LANDS, Ff: [0, 1, 2], Gf: [0, 1], a: [0, 0, 1], b: [0, 0, 1, 1] },
    'Ana and Ben share a city': { FA: PEOPLE, FB: CITIES, GA: TEAMS, GB: LANDS, Ff: [0, 0, 2], Gf: [0, 1], a: [0, 1, 1], b: [0, 0, 1, 1] },
    'Every city is used once': { FA: PEOPLE, FB: CITIES.slice(0, 3), GA: TEAMS, GB: LANDS, Ff: [0, 1, 2], Gf: [0, 1], a: [0, 0, 1], b: [0, 1, 1] },
    'Both teams in Norway': { FA: PEOPLE, FB: CITIES, GA: TEAMS, GB: LANDS, Ff: [0, 1, 2], Gf: [0, 0], a: [0, 1, 1], b: [0, 0, 1, 1] },
    'There are no teams': { FA: PEOPLE, FB: CITIES, GA: [], GB: LANDS, Ff: [0, 1, 2], Gf: [], a: null, b: [0, 0, 1, 1] },
  };
  const routes = s => s.FA.map((_, x) => { const over = s.b[s.Ff[x]], under = s.a ? s.Gf[s.a[x]] : null; return { x, over, under, ok: over === under }; });
  // What the first component forces on the second: for each y, the set of demanded values.
  const forced = s => s.FB.map((_, y) => [...new Set(s.Ff.flatMap((t, x) => (t === y ? [s.Gf[s.a[x]]] : [])))]);
  const fitting = s => forced(s).reduce((n, d) => n * (d.length > 1 ? 0 : d.length ? 1 : s.GB.length), 1);
  const census = s => {
    let all = 0, natural = 0;
    for (const a of functions(s.FA.length, s.GA.length)) for (const b of functions(s.FB.length, s.GB.length)) { all++; natural += routes({ ...s, a, b }).every(r => r.ok); }
    return { all, natural };
  };

  /* ---------- Map first or transform first ---------- */

  const WORDS = ['zero', 'one', 'two', 'three', 'four', 'five', 'six', 'seven', 'eight', 'nine'];
  const FUNS = {
    add: { name: 'n ↦ n + 10', from: 'Nat', to: 'Nat', fn: n => n + 10 },
    flip: { name: 'n ↦ 9 − n', from: 'Nat', to: 'Nat', fn: n => 9 - n },
    parity: { name: 'n ↦ n mod 2', from: 'Nat', to: 'Nat', fn: n => n % 2 },
    word: { name: 'number ↦ its name', from: 'Nat', to: 'String', fn: n => WORDS[n] },
    size: { name: 'word ↦ number of letters', from: 'String', to: 'Nat', fn: w => w.length },
  };
  const LISTS = { Nat: [[3, 1, 2], [2, 2, 5], [4], []], String: [['cat', 'horse', 'ox'], ['ox', 'ox', 'bee'], ['cat'], []] };
  const by = T => (T === 'Nat' ? (p, q) => p - q : (p, q) => (p < q ? -1 : p > q ? 1 : 0));
  const list = { type: T => `List ${T}`, map: (f, xs) => xs.map(f), show: xs => `[${xs.join(', ')}]` };
  const option = { type: T => `Option ${T}`, map: (f, m) => (m ? { v: f(m.v) } : null), show: m => (m ? `some ${m.v}` : 'none') };
  const constant = { type: () => 'Nat', map: (_f, k) => k, show: k => String(k) };
  const FAMILIES = {
    safeHead: { G: option, at: (_T, xs) => (xs.length ? { v: xs[0] } : null), natural: true, why: 'One formula for all types: it looks only at whether the list is empty, and mapping does not change that.' },
    reverse: { G: list, at: (_T, xs) => [...xs].reverse(), natural: true, why: 'Only positions matter. The element from place 1 ends up last, whatever it is.' },
    twice: { G: list, at: (_T, xs) => [...xs, ...xs], natural: true, why: 'It copies elements without looking at them. The copies of f(x) are f of the copies of x.' },
    length: { G: constant, at: (_T, xs) => xs.length, natural: true, why: 'The target functor is constant, so mapping on the right side does nothing. The square says: mapping does not change the length.' },
    sort: { G: list, at: (T, xs) => [...xs].sort(by(T)), natural: false, why: 'It compares elements. If f does not keep the order, sorting before and after f give different lists.' },
    distinct: { G: list, at: (_T, xs) => xs.filter((x, i) => xs.indexOf(x) === i), natural: false, why: 'It asks whether two elements are equal. If f makes different elements equal, more of them are removed after f than before.' },
    'reverse numbers only': { G: list, at: (T, xs) => (T === 'Nat' ? [...xs].reverse() : xs), natural: false, why: 'It asks which type it was given. As long as f stays among the numbers you cannot notice. An f that leaves the numbers, or enters them, reveals it.' },
    'add 1 to numbers': { G: list, at: (T, xs) => (T === 'Nat' ? xs.map(x => x + 1) : xs), natural: false, why: 'It changes the contents. It gets along with n + 10, because n + 1 + 10 = n + 10 + 1, but not with every f.' },
  };
  const run = (fam, fun, i) => {
    const { G, at } = FAMILIES[fam], f = FUNS[fun], xs = LISTS[f.from][i], mapped = xs.map(f.fn), top = at(f.from, xs);
    const over = at(f.to, mapped), under = G.map(f.fn, top);
    return { xs: list.show(xs), mapped: list.show(mapped), over: G.show(over), top: G.show(top), under: G.show(under), ok: G.show(over) === G.show(under), types: { FA: `List ${f.from}`, FB: `List ${f.to}`, GA: G.type(f.from), GB: G.type(f.to) } };
  };
  const samples = Object.keys(FUNS).flatMap(k => LISTS.Nat.map((_, i) => [k, i]));
  const failures = fam => samples.filter(([k, i]) => !run(fam, k, i).ok);

  /* ---------- Repackaging: from n boxes to m boxes ---------- */

  const wiring = (w, n, m) => {
    if (m && !n) return { possible: false, natural: 0, dropped: [], copied: [], iso: false };
    const uses = Array.from({ length: n }, (_, i) => w.filter(j => j === i).length);
    return { possible: true, natural: n ** m, dropped: uses.flatMap((u, i) => (u ? [] : [i])), copied: uses.flatMap((u, i) => (u > 1 ? [i] : [])), iso: uses.every(u => u === 1) };
  };
  const boolFunctions = (n, m) => (2 ** m) ** (2 ** n);

  return { SQUARES, routes, forced, fitting, census, FUNS, LISTS, FAMILIES, run, samples, failures, wiring, boolFunctions };
})();

(() => {
  if (!window.CatsUI) return;
  const L = window.CatsLogic9_1, { list, verdict, button, drawSets, mount, register } = window.CatsUI;
  const marker = '<defs><marker id="mh" viewBox="0 0 10 10" refX="8" refY="5" markerWidth="8" markerHeight="8" markerUnits="userSpaceOnUse" orient="auto"><path d="M1,1 L9,5 L1,9" fill="none" stroke="context-stroke" stroke-width="1.5"/></marker></defs>';

  // The square with a value written at each corner. c: { FA, FB, GA, GB } as [set, value]; e: labels of the four arrows.
  function square(c, e, ok, alt) {
    const box = (x, y, [set, value], cls = '') => `<text class="blob-label" x="${x}" y="${y - 24}">${set}</text><rect class="blob" x="${x - 97}" y="${y - 17}" width="194" height="34" rx="17"/><text x="${x}" y="${y + 5}" text-anchor="middle" style="font:${Math.min(14, 350 / value.length)}px var(--sans);fill:var(--${cls || 'ink'})">${value}</text>`;
    const arrow = (d, x, y, t, cls, anchor = 'middle') => `<g class="map ${cls}"><path d="${d}" marker-end="url(#mh)"/><text x="${x}" y="${y}" style="text-anchor:${anchor}">${t}</text></g>`;
    return `<svg viewBox="0 0 460 235" style="max-width:32rem;margin:auto" role="img" aria-label="${alt}">${marker}
${arrow('M200,50 H262', 230, 42, e.top, 'a')}${arrow('M200,185 H262', 230, 177, e.bottom, 'a')}${arrow('M28,72 V160', 38, 120, e.left, 'b', 'start')}${arrow('M434,72 V160', 424, 120, e.right, 'b', 'end')}
${box(100, 50, c.FA)}${box(362, 50, c.FB)}${box(100, 185, c.GA)}${box(362, 185, c.GB, ok ? 'good' : 'bad')}</svg>`;
  }

  register('x9_1-square', root => {
    let s, which, x;
    const load = n => { which = n; s = structuredClone(L.SQUARES[n]); x = 0; };
    load('Everybody in a different city');
    const grid = (title, from, to, values, key) => `<div><b>${title}</b><div class="table"><table class="grid-table"><tr><th></th>${to.map(t => `<th scope="col">${t}</th>`).join('')}</tr>${from.map((f, i) => `<tr><th scope="row">${f}</th>${to.map((t, j) => `<td>${button(values?.[i] === j ? '●' : '', values?.[i] === j, `data-cell="${key},${i},${j}" aria-label="${f} goes to ${t}"`)}</td>`).join('')}</tr>`).join('')}</table></div></div>`;
    mount(root, () => {
      const none = !s.GA.length, head = `<h4>One square, looked at with elements</h4>
<p>The horizontal arrows are fixed: Ff says in which city a person works, and Gf in which country a team is based. You build the vertical ones: α<sub>a</sub> puts each person in a team, and α<sub>b</sub> puts each city in a country.</p>
<div class="bar">${Object.keys(L.SQUARES).map(n => button(n, n === which, `data-act="load:${n}"`)).join('')}</div>`;
      if (none) return `${head}<div aria-live="polite"><p>${verdict(false, '<b>There is no component α<sub>a</sub> at all.</b>')} Ana has to go somewhere, and the set of teams is empty. There is no function from a non-empty set to the empty set. So there is no family, and the question of naturality does not come up. Between these two functors there is no natural transformation.</p></div>`;
      const rs = L.routes(s), r = rs[x], bad = rs.filter(q => !q.ok), f = L.forced(s), n = L.census(s), fit = L.fitting(s), unused = s.FB.filter((_, y) => !f[y].length);
      const wants = s.FB.flatMap((c, y) => (f[y].length ? [`${c} → ${f[y].length > 1 ? '<b>two different countries at once</b>' : s.GB[f[y][0]]} (because of ${list(s.FA.filter((_, i) => s.Ff[i] === y))})`] : []));
      const over = s.GB[r.over], under = s.GB[r.under];
      return `${head}
<div class="cols" style="grid-template-columns:repeat(auto-fit,minmax(14rem,1fr))">${grid('α<sub>a</sub>: person → team', s.FA, s.GA, s.a, 'a')}${grid('α<sub>b</sub>: city → country', s.FB, s.GB, s.b, 'b')}</div>
<div class="bar">Follow: ${s.FA.map((p, i) => button(p, i === x, `data-act="x:${i}"`)).join('')}</div>
${square({ FA: ['F a', s.FA[x]], FB: ['F b', s.FB[s.Ff[x]]], GA: ['G a', s.GA[s.a[x]]], GB: ['G b', r.ok ? over : `${over} ≠ ${under}`] }, { top: 'Ff', bottom: 'Gf', left: 'αₐ', right: 'α_b'.replace('_b', '<tspan dy="4" font-size="75%">b</tspan>') }, r.ok, `${s.FA[x]}: over the city, ${over}; over the team, ${under}`)}
<ul class="checks" aria-live="polite">
<li>${verdict(r.ok, `${s.FA[x]}, first across and then down: ${s.FB[s.Ff[x]]}, ${over}. First down and then across: ${s.GA[s.a[x]]}, ${under}.`)}</li>
<li>${verdict(!bad.length, bad.length ? `The square does not commute. It fails for ${list(bad.map(q => s.FA[q.x]))}.` : '<b>The square commutes</b>: both ways agree for every person. So your two components form a natural transformation. (The only other squares are those of the two identities, and they always commute.)')}</li>
<li>What your α<sub>a</sub> demands of α<sub>b</sub>: ${wants.join('; ')}.${unused.length ? ` Nobody works in ${list(unused)}, so nothing is demanded there, and even a silly answer is allowed.` : ' Every city is used, so no freedom is left.'} That leaves <b>${fit}</b> possible α<sub>b</sub>.${fit ? '' : ' No α<sub>b</sub> can repair this. Change α<sub>a</sub>.'}</li>
<li>In total there are ${n.all} families (α<sub>a</sub>, α<sub>b</sub>), and ${n.natural} of them are natural.</li></ul>`;
    }, d => {
      if (d.cell) { const [k, i, j] = d.cell.split(','); s[k][+i] = +j; if (k === 'a') x = +i; else { const p = s.Ff.indexOf(+i); if (p >= 0 && s.Ff[x] !== +i) x = p; } return; }
      if (!d.act) return false;
      if (d.act.startsWith('load:')) load(d.act.slice(5)); else x = +d.act.slice(2);
    });
  });

  register('x9_1-routes', root => {
    let fam = 'safeHead', fun = 'add', i = 0, searched = null;
    mount(root, () => {
      const F = L.FAMILIES[fam], f = L.FUNS[fun], r = L.run(fam, fun, i), bad = L.failures(fam);
      const note = searched === null ? '' : searched
        ? `<p><b>Found one.</b> ${bad.length} of the ${L.samples.length} squares that this tool can test break. One is enough: the family is not natural. ${F.why}</p>`
        : `<p><b>None of the ${L.samples.length} samples breaks.</b> That is evidence and not a proof, because there are infinitely many types, functions and lists. But this family is natural, and here is the reason. ${F.why}</p>`;
      return `<h4>Map first, or transform first?</h4>
<p>Choose a family α, a function f and a list. The tool walks both ways through the square.</p>
<div class="bar"><b>α</b> ${Object.keys(L.FAMILIES).map(k => button(k, k === fam, `data-act="fam:${k}"`)).join('')}</div>
<div class="bar"><b>f</b> ${Object.entries(L.FUNS).map(([k, g]) => button(g.name, k === fun, `data-act="fun:${k}"`)).join('')}</div>
<div class="bar"><b>list</b> ${L.LISTS[f.from].map((xs, k) => button(`[${xs.join(', ')}]`, k === i, `data-act="list:${k}"`)).join('')}</div>
${square({ FA: [r.types.FA, r.xs], FB: [r.types.FB, r.mapped], GA: [r.types.GA, r.top], GB: [r.types.GB, r.ok ? r.over : 'two different results'] }, { top: 'map f', bottom: 'map f', left: 'α', right: 'α' }, r.ok, `map first gives ${r.over}, transform first gives ${r.under}`)}
<div class="table"><table><tr><th>Map first</th><td>${r.xs}</td><td>→ ${r.mapped}</td><td>→ <span class="${r.ok ? 'ok' : 'no'}">${r.over}</span></td></tr><tr><th>Transform first</th><td>${r.xs}</td><td>→ ${r.top}</td><td>→ <span class="${r.ok ? 'ok' : 'no'}">${r.under}</span></td></tr></table></div>
<p aria-live="polite">${verdict(r.ok, r.ok ? `Same result for this f and this list.${F.G.type('A') === 'Nat' ? ' The lower “map f” belongs to a constant functor, so it does nothing.' : ''}` : 'Different results. This square does not commute, so this family is not a natural transformation.')}</p>
<div class="bar">${button('Search for a broken square', null, 'data-act="search"')}</div><div aria-live="polite">${note}</div>`;
    }, d => {
      const [k, v] = (d.act ?? '').split(/:(.*)/);
      if (k === 'fam') fam = v; else if (k === 'fun') { fun = v; } else if (k === 'list') i = +v;
      else if (k === 'search') { const b = L.failures(fam); searched = b.length > 0; if (searched) [fun, i] = b[0]; return; }
      else return false;
      searched = null;
    });
  });

  register('x9_1-wiring', root => {
    let n = 3, m = 2, w = [2, 0], sel = 0;
    const letter = i => 'abc'[i], num = k => k.toLocaleString('en');
    mount(root, () => {
      const r = L.wiring(w, n, m), old = Array.from({ length: n }, (_, i) => letter(i)), now = w.map(j => old[j]), up = xs => `(${xs.map(x => x.toUpperCase()).join(', ')})`, low = xs => `(${xs.join(', ')})`;
      const pick = (k, v, t) => `<div class="bar">${t} ${[0, 1, 2, 3].map(q => button(q, q === v, `data-act="${k}:${q}"`)).join('')}</div>`;
      const s = n === 1 ? '' : 's';
      const body = !r.possible
        ? `<p aria-live="polite">${verdict(false, `<b>Impossible.</b> There is no old box to look into, so nothing can be put into the ${m} new ${m === 1 ? 'box' : 'boxes'}. An element of an unknown type cannot be made up. (Take A empty: the empty container still exists, and there is nothing to send it to.) So there is no natural transformation.`)}</p>`
        : `<p>${m ? 'Click a new box, then the old box whose content it should copy.' : 'With no new boxes there is nothing to wire.'}</p>${drawSets([{ name: 'new', items: w.map((_, i) => String(i + 1)) }, { name: 'old', items: old }], w.map((j, i) => ({ from: [0, i], to: [1, j], cls: 'b' })), () => true, m ? [0, sel] : null, r.dropped.map(i => [1, i]))}
<div class="table"><table><tr><th>Repackage, then map</th><td>${low(old)}</td><td>→ ${low(now)}</td><td>→ ${up(now)}</td></tr><tr><th>Map, then repackage</th><td>${low(old)}</td><td>→ ${up(old)}</td><td>→ ${up(now)}</td></tr></table></div>
<ul class="checks" aria-live="polite">
<li>${r.dropped.length ? `Thrown away: ${list(r.dropped.map(letter))}. ` : 'Nothing is thrown away. '}${r.copied.length ? `Copied: ${list(r.copied.map(letter))}.` : 'Nothing is copied.'}</li>
<li>${verdict(r.iso, r.iso ? 'Every old box is used exactly once, so you can undo the repackaging. This is a natural isomorphism.' : `Not a natural isomorphism: ${r.dropped.length ? 'what was thrown away is lost' : 'the copies are always equal, so a container with different contents in those boxes is never reached'}.`)}</li>
<li>There ${r.natural === 1 ? 'is <b>1</b> wiring, and so 1 natural transformation' : `are <b>${num(r.natural)}</b> wirings, and so ${num(r.natural)} natural transformations`}. Compare: for A = Bool alone there ${L.boolFunctions(n, m) === 1 ? 'is 1 function' : `are ${num(L.boolFunctions(n, m))} functions`} from ${n} box${n === 1 ? '' : 'es'} to ${m}.</li></ul>`;
      return `<h4>Repackaging by wires</h4>
<p>The old container has a fixed number of boxes, and so has the new one. f turns small letters into capitals.</p>
${pick('n', n, 'Old boxes:')}${pick('m', m, 'New boxes:')}${body}`;
    }, d => {
      if (d.dot) { const [c, i] = d.dot.split(',').map(Number); if (c === 0) sel = i; else if (m) { w[sel] = i; sel = (sel + 1) % m; } else return false; return; }
      const [k, v] = (d.act ?? '').split(':');
      if (k === 'n') n = +v; else if (k === 'm') m = +v; else return false;
      w = Array.from({ length: m }, (_, i) => (n ? i % n : 0)); sel = 0;
    });
  });
})();
