// Lecture III 6.1. CatsLogic6_1 is pure and tested in test/III/6.1.test.mjs; the rest draws it.
window.CatsLogic6_1 = (() => {
  /* ---------- One list, many descriptions ---------- */
  // A description of a list: n places, a list of places, and a value for each place.
  const TARGET = [5, 7, 5];
  const fill = (places, values) => places.map(i => values[i]);
  const hits = (places, values) => fill(places, values).join() === TARGET.join();
  const all = (len, k) => (len === 0 ? [[]] : k === 0 ? [] : all(len - 1, k).flatMap(p => Array.from({ length: k }, (_, i) => [...p, i])));
  // How many descriptions of the target with n places, if the values are 5 or 7?
  const count = n => all(n, 2).map(v => v.map(b => (b ? 7 : 5))).reduce((sum, v) => sum + all(TARGET.length, n).filter(p => hits(p, v)).length, 0);

  /* ---------- Ferries ---------- */
  // Both banks are the order 0 ≤ 1. West: Ash → Birch. East: Xanten → Yarm.
  const WEST = ['Ash', 'Birch'], EAST = ['Xanten', 'Yarm'];
  const FERRIES = { red: { dock: 1, land: 0, fare: 3, km: 1 }, blue: { dock: 1, land: 0, fare: 5, km: 2 }, green: { dock: 0, land: 1, fare: 4, km: 3 } };
  const journeys = (on, c, d) => on.filter(k => c <= FERRIES[k].dock && FERRIES[k].land <= d);
  const route = (k, c, d) => [c !== FERRIES[k].dock ? 'road' : '', k, FERRIES[k].land !== d ? 'road' : ''].filter(Boolean).join(' + ');
  // dimap needs a road c2 → c in the west and d → d2 in the east.
  const lift = (on, [c, d], [c2, d2]) => ({ west: c2 <= c, east: d <= d2, from: journeys(on, c, d), to: journeys(on, c2, d2) });

  /* ---------- Relations between two orders ---------- */
  const N = 5, has = (R, c, d) => R.has(`${c},${d}`);
  const make = test => { const R = new Set(); for (let c = 0; c < N; c++) for (let d = 0; d < N; d++) if (test(c, d)) R.add(`${c},${d}`); return R; };
  const closure = R => make((c2, d2) => { for (let c = c2; c < N; c++) for (let d = 0; d <= d2; d++) if (has(R, c, d)) return true; return false; });
  const missing = R => [...closure(R)].filter(x => !R.has(x)).map(x => x.split(',').map(Number));
  // For a missing cell: a cell of R that demands it.
  const demandedBy = (R, [c2, d2]) => { for (let c = c2; c < N; c++) for (let d = d2; d >= 0; d--) if (has(R, c, d)) return [c, d]; return null; };
  const left = (R, c) => { for (let d = 0; d < N; d++) if (has(R, c, d)) return d; return null; };
  const right = (R, d) => { for (let c = N - 1; c >= 0; c--) if (has(R, c, d)) return c; return null; };
  const PRESETS = {
    'c ≤ d': (c, d) => c <= d, 'c < d': (c, d) => c < d, '2c ≤ d + 1': (c, d) => 2 * c <= d + 1,
    'c = d': (c, d) => c === d, 'c + d is even': (c, d) => (c + d) % 2 === 0, 'd ≤ c': (c, d) => d <= c,
  };

  /* ---------- One square or two ---------- */
  const ROAD = { west: 2, east: 6 };
  // A journey is described by its ferry and by the roads it uses.
  const FAMILIES = {
    fare: { name: 'the fare of the ferry', at: j => FERRIES[j.k].fare },
    total: { name: 'all kilometres', at: j => FERRIES[j.k].km + (j.west ? ROAD.west : 0) + (j.east ? ROAD.east : 0) },
    half: { name: 'kilometres from the dock on', at: j => FERRIES[j.k].km + (j.east ? ROAD.east : 0) },
  };
  const TARGETS = {
    still: { name: 'a road changes nothing', west: 0, east: 0 },
    adds: { name: 'a road adds its length', west: ROAD.west, east: ROAD.east },
  };
  // Start from ferry k between Birch and Xanten, and add the roads in `add`.
  const square = (family, target, k, add) => {
    const a = FAMILIES[family].at, t = TARGETS[target], start = { k, west: false, east: false }, end = { k, west: add.west, east: add.east };
    const first = a(end), n = a(start), after = n + (add.west ? t.west : 0) + (add.east ? t.east : 0);
    return { n, first, after, ok: first === after };
  };
  const ADD = { left: { west: true, east: false }, right: { west: false, east: true }, pair: { west: true, east: true } };
  const verdicts = (family, target) => Object.fromEntries(Object.entries(ADD).map(([n, add]) => [n, ['red', 'blue'].every(k => square(family, target, k, add).ok)]));

  return { TARGET, fill, hits, count, WEST, EAST, FERRIES, journeys, route, lift, N, has, make, closure, missing, demandedBy, left, right, PRESETS, ROAD, FAMILIES, TARGETS, ADD, square, verdicts };
})();

(() => {
  if (!window.CatsUI) return;
  const L = window.CatsLogic6_1, { verdict, button, mount, register } = window.CatsUI;

  register('x6_1-describe', root => {
    let places = [0, 1, 2], values = [5, 7, 5], found = [];
    const key = () => `${values.length}|${places}|${values}`;
    const note = () => { if (L.hits(places, values) && !found.includes(key())) found.push(key()); };
    note();
    mount(root, () => {
      const n = values.length, out = L.fill(places, values), ok = L.hits(places, values);
      const unused = values.map((_, i) => i).filter(i => !places.includes(i));
      return `<h4>Describe the list [5, 7, 5]</h4>
<p>A description has a number of places, a list <b>of places</b>, and a value for every place. Change all three. How many descriptions of [5, 7, 5] can you find?</p>
<div class="bar"><b>How many places?</b> ${[0, 1, 2, 3, 4].map(k => button(k, k === n, `data-act="n:${k}"`)).join('')}</div>
<div class="bar"><b>Values</b> ${n ? values.map((v, i) => button(`place ${i}: ${v}`, null, `data-act="v:${i}" aria-label="place ${i} holds ${v}, change it"`)).join('') : 'no place, so there is nothing to fill'}</div>
<div class="bar"><b>List of places</b> ${values.map((_, i) => button(`add ${i}`, null, `data-act="p:${i}"${places.length >= 5 ? ' disabled' : ''}`)).join('')}${button('remove the last', null, `data-act="pop"${places.length ? '' : ' disabled'}`)}${button('empty', null, 'data-act="clear"')}</div>
<p>s = [${places.join(', ')}] &nbsp; and x = (${values.join(', ')}) &nbsp; give the list <b>[${out.join(', ')}]</b>.</p>
<ul class="checks" aria-live="polite"><li>${verdict(ok, ok ? 'This is a description of [5, 7, 5].' : 'This describes another list.')}</li>
<li>${unused.length ? `Place ${unused.join(' and place ')} ${unused.length > 1 ? 'are' : 'is'} never used. That is allowed.` : n ? 'Every place is used.' : 'Without places the only list is the empty one.'}</li>
<li>${n < 2 ? `With ${n} ${n === 1 ? 'place' : 'places'} there is no description of [5, 7, 5], because it contains two different numbers.` : `With ${n} places and only the values 5 and 7 there are ${L.count(n)} descriptions of [5, 7, 5].`}</li>
<li><b>Found so far: ${found.length}.</b> ${found.length > 1 ? 'They are different descriptions, and all of them mean the same list.' : ''}</li></ul>`;
    }, e => {
      const [a, v] = (e.act ?? '').split(':');
      if (a === 'n') { const k = +v; values = Array.from({ length: k }, (_, i) => values[i] ?? 5); places = places.filter(i => i < k); }
      else if (a === 'v') values = values.map((x, i) => (i === +v ? 12 - x : x));
      else if (a === 'p') { if (places.length < 5) places = [...places, +v]; }
      else if (a === 'pop') places = places.slice(0, -1);
      else if (a === 'clear') places = [];
      else return false;
      note();
    });
  });

  register('x6_1-ferries', root => {
    let on = ['red', 'blue', 'green'], from = [1, 0], to = [0, 1];
    const pos = { Ash: [70, 190], Birch: [70, 60], Xanten: [370, 60], Yarm: [370, 190] };
    const colour = { red: 'var(--bad)', blue: 'var(--cat)', green: 'var(--good)' };
    const path = { red: 'M92,48 Q220,14 346,48', blue: 'M92,70 Q220,104 346,70', green: 'M92,190 L346,190' }, label = { red: [220, 24], blue: [220, 106], green: [220, 182] };
    const small = 'style="font:13px var(--sans);fill:var(--soft);text-anchor:middle"';
    const map = () => `<svg viewBox="0 0 440 235" style="max-width:27rem" role="img" aria-label="Map. West bank: a road from Ash to Birch. East bank: a road from Xanten to Yarm. Ferries running: ${on.length ? on.join(', ') : 'none'}."><defs><marker id="m61" viewBox="0 0 10 10" refX="8" refY="5" markerWidth="8" markerHeight="8" markerUnits="userSpaceOnUse" orient="auto"><path d="M1,1 L9,5 L1,9" fill="none" stroke="context-stroke" stroke-width="1.5"/></marker></defs>
<rect x="150" y="0" width="140" height="235" style="fill:var(--cat-bg)"/><text x="220" y="225" ${small}>river</text>
${[['M70,172 L70,82', 44, 131], ['M370,82 L370,172', 396, 131]].map(([d, x, y]) => `<path d="${d}" marker-end="url(#m61)" style="fill:none;stroke:var(--soft);stroke-width:2"/><text x="${x}" y="${y}" ${small}>road</text>`).join('')}
${on.map(k => `<path d="${path[k]}" marker-end="url(#m61)" style="fill:none;stroke:${colour[k]};stroke-width:2.4"/><text x="${label[k][0]}" y="${label[k][1]}" style="font:600 13px var(--sans);fill:${colour[k]};text-anchor:middle">${k}</text>`).join('')}
${Object.entries(pos).map(([n, [x, y]]) => `<text x="${x}" y="${y + 5}" style="font:600 16px var(--sans);fill:var(--ink);text-anchor:middle">${n}</text>`).join('')}</svg>`;
    mount(root, () => {
      const [c, d] = from, [c2, d2] = to, r = L.lift(on, from, to), name = (a, b) => `P(${L.WEST[a]}, ${L.EAST[b]})`;
      const cells = [0, 1].map(a => `<tr><th scope="row">from ${L.WEST[a]}</th>${[0, 1].map(b => { const js = L.journeys(on, a, b); return `<td><b>${js.length}</b>${js.length ? `<br>${js.map(k => L.route(k, a, b)).join('<br>')}` : '<br>not related'}</td>`; }).join('')}</tr>`).join('');
      const pick = (label, act, cur) => `<div class="bar"><b>${label}</b> ${[0, 1].flatMap(a => [0, 1].map(b => button(name(a, b), cur[0] === a && cur[1] === b, `data-act="${act}:${a}${b}"`))).join('')}</div>`;
      const roads = [c2 !== c ? 'the road Ash → Birch in front' : '', d2 !== d ? 'the road Xanten → Yarm behind' : ''].filter(Boolean);
      let text;
      if (!r.west || !r.east) text = `<li>${verdict(false, `No function from the roads. ${!r.west ? 'It would need a road from Birch to Ash.' : ''} ${!r.east ? 'It would need a road from Yarm to Xanten.' : ''}`)}</li>`;
      else {
        const extra = r.to.filter(k => !r.from.includes(k));
        text = `<li>${verdict(true, roads.length ? `The function ${name(c, d)} → ${name(c2, d2)} puts ${roads.join(' and ')}.` : 'Two identities: the function changes nothing.')}</li>
<li>${r.from.length ? r.from.map(k => `${L.route(k, c, d)} ↦ ${L.route(k, c2, d2)}`).join(';&ensp;') : `${name(c, d)} is empty, so this is the function from the empty set. ${r.to.length ? 'Nothing forbids the target to have more.' : ''}`}</li>
${r.from.length && extra.length ? `<li>Not reached: ${extra.map(k => L.route(k, c2, d2)).join(', ')}. The target may have reasons of its own.</li>` : ''}`;
      }
      return `<h4>Journeys across a river</h4>
<p>All roads and ferries run in one direction. Switch ferries on and off, and watch the four sets.</p>
<div class="bar"><b>Ferries</b> ${Object.keys(L.FERRIES).map(k => button(k, on.includes(k), `data-act="ferry:${k}"`)).join('')}</div>
<div class="cols"><div>${map()}</div><div class="table"><table><tr><th></th><th scope="col">to Xanten</th><th scope="col">to Yarm</th></tr>${cells}</table></div></div>
${pick('Start in', 'from', from)}${pick('End in', 'to', to)}
<ul class="checks" aria-live="polite">${text}</ul>`;
    }, e => {
      const [a, v] = (e.act ?? '').split(':');
      if (a === 'ferry') on = Object.keys(L.FERRIES).filter(k => (k === v ? !on.includes(k) : on.includes(k)));
      else if (a === 'from') from = [+v[0], +v[1]];
      else if (a === 'to') to = [+v[0], +v[1]];
      else return false;
    });
  });

  register('x6_1-closed', root => {
    let R = L.make(L.PRESETS['c = d']), which = 'c = d';
    const range = [...Array(L.N).keys()];
    mount(root, () => {
      const miss = L.missing(R), isMissing = (c, d) => miss.some(m => m[0] === c && m[1] === d), closed = !miss.length;
      const rows = [...range].reverse().map(c => `<tr><th scope="row">c = ${c}</th>${range.map(d => { const yes = L.has(R, c, d), m = isMissing(c, d); return `<td class="${m ? 'clash' : ''}">${button(yes ? '●' : m ? '!' : '', yes, `data-cell="${c},${d}" aria-label="c = ${c}, d = ${d}: ${yes ? 'related' : m ? 'not related, but demanded' : 'not related'}"`)}</td>`; }).join('')}</tr>`).join('');
      const ls = range.map(c => L.left(R, c)), rs = range.map(d => L.right(R, d));
      const line = (letter, v, xs) => xs.map((y, i) => `${letter}(${i}) = ${y === null ? '–' : y}`).join(', ');
      const example = miss.length ? (() => { const [c2, d2] = miss[0], [c, d] = L.demandedBy(R, miss[0]); return `For example, (${c}, ${d}) is in it, ${c2 === c ? '' : `${c2} ≤ ${c}`}${c2 !== c && d2 !== d ? ' and ' : ''}${d2 === d ? '' : `${d} ≤ ${d2}`}, but (${c2}, ${d2}) is not in it.`; })() : '';
      return `<h4>Which tables are profunctors?</h4>
<p>Both categories are the order 0 ≤ 1 ≤ 2 ≤ 3 ≤ 4. A dot at (c, d) means “related”. Click cells to change the table. A cell with <b>!</b> is demanded by another one.</p>
<div class="bar">${Object.keys(L.PRESETS).map(n => button(n, n === which, `data-act="load:${n}"`)).join('')}${button('clear', null, 'data-act="clear"')}</div>
<div class="table"><table class="grid-table">${rows}<tr><th></th>${range.map(d => `<th scope="col">d = ${d}</th>`).join('')}</tr></table></div>
<div class="bar">${button('Add what is demanded', null, `data-act="close"${closed ? ' disabled' : ''}`)}</div>
<ul class="checks" aria-live="polite">
<li>${verdict(closed, closed ? 'A profunctor: with every dot, all cells below it and to its right have one.' : `Not a profunctor. ${example} ${miss.length === 1 ? 'One cell is' : `${miss.length} cells are`} missing.`)}</li>
${closed ? `<li>${verdict(!ls.includes(null), `First dot in each row: ${line('L', 'c', ls)}. ${ls.includes(null) ? 'An empty row has no first dot, so no function L describes this table.' : 'So “related” means L(c) ≤ d.'}`)}</li>
<li>${verdict(!rs.includes(null), `Highest dot in each column: ${line('R', 'd', rs)}. ${rs.includes(null) ? 'An empty column has no highest dot, so no function R describes this table.' : 'So “related” means c ≤ R(d).'}`)}</li>
<li>${!ls.includes(null) && !rs.includes(null) ? '<b>One table, two descriptions: L is left adjoint to R.</b>' : 'Still a profunctor. A profunctor need not come from a function.'}</li>` : ''}</ul>`;
    }, e => {
      if (e.cell) { R = new Set(R); R.has(e.cell) ? R.delete(e.cell) : R.add(e.cell); which = null; return; }
      if (!e.act) return false;
      if (e.act === 'clear') { R = new Set(); which = null; }
      else if (e.act === 'close') { R = L.closure(R); which = null; }
      else { which = e.act.slice(5); R = L.make(L.PRESETS[which]); }
    });
  });

  register('x6_1-square', root => {
    let family = 'half', target = 'adds', k = 'red', add = 'right';
    const words = { left: 'the west road in front', right: 'the east road behind', pair: 'both roads' };
    const why = (f, t) => {
      if (f === 'fare') return t === 'still' ? 'The fare depends on the ferry only, and no road changes a number here. Natural.' : 'The fare does not grow when a road is added, but the numbers on the other side do.';
      if (f === 'total') return t === 'adds' ? 'Measuring the whole journey is the same as adding the lengths of the pieces. Natural.' : 'The total grows with every road, but on the other side a road changes nothing.';
      return t === 'adds' ? 'This family forgets the west road and counts the east road. It passes the test on the right side and fails on the left.' : 'This family counts the east road, which should change nothing here. It passes the test on the left side and fails on the right.';
    };
    mount(root, () => {
      const s = L.square(family, target, k, L.ADD[add]), v = L.verdicts(family, target);
      const row = (n, label) => `<li>${verdict(v[n], `${label}: ${v[n] ? 'both ways agree, for every ferry.' : 'the two ways differ.'}`)}</li>`;
      return `<h4>One square, or two</h4>
<p>P(c, d) is the set of journeys, and Q(c, d) is the set of numbers. α gives a number to every journey. The west road is ${L.ROAD.west} km long, the east road ${L.ROAD.east} km, the red ferry goes ${L.FERRIES.red.km} km and the blue one ${L.FERRIES.blue.km} km.</p>
<div class="bar"><b>α is</b> ${Object.entries(L.FAMILIES).map(([n, f]) => button(f.name, n === family, `data-act="family:${n}"`)).join('')}</div>
<div class="bar"><b>In Q</b> ${Object.entries(L.TARGETS).map(([n, t]) => button(t.name, n === target, `data-act="target:${n}"`)).join('')}</div>
<div class="bar"><b>Start in P(Birch, Xanten) with</b> ${['red', 'blue'].map(n => button(n, n === k, `data-act="k:${n}"`)).join('')}</div>
<div class="bar"><b>Add</b> ${Object.entries(words).map(([n, w]) => button(w, n === add, `data-act="add:${n}"`)).join('')}</div>
<div class="table"><table><tr><th>first add, then α</th><td>${k} ↦ ${[L.ADD[add].west ? 'road' : '', k, L.ADD[add].east ? 'road' : ''].filter(Boolean).join(' + ')} ↦</td><td class="${s.ok ? '' : 'clash'}"><b>${s.first}</b></td></tr><tr><th>first α, then add</th><td>${k} ↦ ${s.n} ↦</td><td class="${s.ok ? '' : 'clash'}"><b>${s.after}</b></td></tr></table></div>
<p>${verdict(s.ok, s.ok ? 'The same number both ways.' : 'Two different numbers.')} Over all choices:</p>
<ul class="checks" aria-live="polite">${row('left', 'Left end, with d held still')}${row('right', 'Right end, with c held still')}${row('pair', 'Both ends at once')}
<li>${why(family, target)}</li></ul>`;
    }, e => {
      const [a, v] = (e.act ?? '').split(':');
      if (a === 'family') family = v; else if (a === 'target') target = v; else if (a === 'k') k = v; else if (a === 'add') add = v; else return false;
    });
  });
})();
