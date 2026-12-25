// Lecture II 4.2. CatsLogic4_2 is pure and tested in test/II/4.2.test.mjs; the rest draws it.
window.CatsLogic4_2 = (() => {
  /* ---------- Flights: functors from the shape E ⇉ V ---------- */
  // flights: [name, from, to], as indices into cities. at: where to draw the cities.
  const MAPS = {
    'Three flights': { cities: ['Oslo', 'Graz', 'Linz'], at: [[70, 40], [350, 40], [210, 165]], flights: [['1', 0, 1], ['2', 1, 2], ['3', 0, 2]] },
    'A round trip': { cities: ['Oslo', 'Graz', 'Linz'], at: [[70, 40], [350, 40], [210, 165]], flights: [['1', 0, 1], ['2', 1, 0]] },
    'A sightseeing flight': { cities: ['Oslo', 'Graz'], at: [[90, 90], [330, 90]], flights: [['1', 0, 1], ['2', 1, 1]] },
    'Two flights, same route': { cities: ['Oslo', 'Graz'], at: [[90, 90], [330, 90]], flights: [['1', 0, 1], ['2', 0, 1]] },
    'All flights cancelled': { cities: ['Oslo', 'Graz', 'Linz'], at: [[70, 40], [350, 40], [210, 165]], flights: [] },
  };
  // From C(E,–): fam = { id: flight, s: city, t: city }. The two squares, at the identity.
  const flightCheck = (m, fam) => {
    const f = m.flights[fam.id];
    return { s: { want: f[1], ok: f[1] === fam.s }, t: { want: f[2], ok: f[2] === fam.t } };
  };
  const flightCount = (m, from) => {
    const e = m.flights.length, v = m.cities.length;
    if (from === 'V') return { families: v, natural: v };
    let natural = 0;
    for (let id = 0; id < e; id++) for (let s = 0; s < v; s++) for (let t = 0; t < v; t++) { const c = flightCheck(m, { id, s, t }); natural += c.s.ok && c.t.ok; }
    return { families: e * v * v, natural };
  };

  /* ---------- Any small category ---------- */
  // sets: the elements of F at each object. maps: F on each arrow, as an array of indices.
  const obj = (...names) => names.map(n => [n]);
  const button2 = { objects: obj('•'), arrows: [['s', '•', '•']], table: { 's s': 'id•' }, a: '•' };
  const PRESETS = {
    'A chain': { objects: obj('a', 'x', 'y'), arrows: [['f', 'a', 'x'], ['g', 'x', 'y'], ['gf', 'a', 'y']], table: { 'g f': 'gf' }, a: 'a',
      sets: { a: ['1', '2', '3'], x: ['red', 'blue'], y: ['+', '−'] }, maps: { f: [0, 0, 1], g: [1, 1], gf: [1, 1, 1] } },
    'The button, swapping': { ...button2, sets: { '•': ['on', 'off'] }, maps: { s: [1, 0] } },
    'The button, broken': { ...button2, sets: { '•': ['on', 'off'] }, maps: { s: [0, 1] } },
    'Turning by a third': { objects: obj('•'), arrows: [['r', '•', '•'], ['rr', '•', '•']], table: { 'r r': 'rr', 'r rr': 'id•', 'rr r': 'id•', 'rr rr': 'r' }, a: '•',
      sets: { '•': ['north', 'east', 'west', 'centre'] }, maps: { r: [1, 2, 0, 3], rr: [2, 0, 1, 3] } },
    'An object out of reach': { objects: obj('a', 'x', 'z'), arrows: [['p', 'a', 'x'], ['q', 'a', 'x']], table: {}, a: 'a',
      sets: { a: ['1', '2'], x: ['red', 'blue'], z: ['A', 'B', 'C'] }, maps: { p: [0, 1], q: [1, 1] } },
    'Nothing at a': { objects: obj('a', 'x'), arrows: [['f', 'a', 'x']], table: {}, a: 'a', sets: { a: [], x: ['red', 'blue'] }, maps: { f: [] } },
  };
  const cat = name => window.CatsLogic.category(PRESETS[name]);
  const act = (name, f, v) => (cat(name).get(f).identity ? v : PRESETS[name].maps[f][v]);
  const out = (name, a) => cat(name).arrows.filter(h => h.from === a);
  // The transformation made from q: h goes to F h (q).
  const flood = (name, a, q) => Object.fromEntries(out(name, a).map(h => [h.name, act(name, h.name, q)]));
  const isId = n => n.startsWith('id');
  // All squares, element by element: for g : x → y and h : a → x compare α(g ∘ h) with F g (α h).
  const squares = (name, a) => {
    const c = cat(name);
    return out(name, a).flatMap(h => c.arrows.filter(g => !g.identity && g.from === h.to).map(g => ({ g: g.name, h: h.name, gh: c.comp(g.name, h.name) })));
  };
  const broken = (name, a, fam) => squares(name, a).filter(({ g, h, gh }) => fam[gh] !== act(name, g, fam[h]));
  const count = (name, a) => {
    const hs = out(name, a), sizes = hs.map(h => PRESETS[name].sets[h.to].length);
    const families = sizes.reduce((p, n) => p * n, 1);
    let natural = 0;
    for (let k = 0; k < families; k++) {
      let r = k; const fam = {};
      hs.forEach((h, i) => { fam[h.name] = r % sizes[i]; r = Math.floor(r / sizes[i]); });
      natural += !broken(name, a, fam).length;
    }
    return { families, natural };
  };
  // Does F respect composition? (used by the tests)
  const lawful = name => { const c = cat(name); return c.arrows.every(f => c.arrows.every(g => f.to !== g.from || PRESETS[name].sets[f.from].every((_, v) => act(name, c.comp(g.name, f.name), v) === act(name, g.name, act(name, f.name, v))))); };

  /* ---------- A box that hides a value of F A, for A = {red, green, blue} ---------- */

  const COLOURS = ['red', 'green', 'blue'];
  const pairs = COLOURS.flatMap(p => COLOURS.map(q => [p, q]));
  const HIDERS = {
    list: { name: 'List x', values: [[], ...COLOURS.map(c => [c]), ...pairs], map: (k, v) => v.map(k), show: v => `[${v.join(', ')}]`, note: 'lists with at most two entries' },
    option: { name: 'Option x', values: [[], ...COLOURS.map(c => [c])], map: (k, v) => v.map(k), show: v => (v.length ? `some ${v[0]}` : 'none'), note: 'none, or some colour' },
    reader: { name: 'Bool → x', values: pairs, map: (k, v) => v.map(k), show: v => `true ↦ ${v[0]}, false ↦ ${v[1]}`, note: 'functions from Bool to colours' },
    plain: { name: 'x', values: COLOURS.map(c => [c]), map: (k, v) => v.map(k), show: v => v[0], note: 'one colour' },
  };
  const PROBES = {
    unit: { name: 'always •', fn: () => '•', to: 'Unit' },
    red: { name: 'is it red?', fn: c => (c === 'red' ? 'yes' : 'no'), to: 'Bool' },
    long: { name: 'more than 3 letters?', fn: c => (c.length > 3 ? 'yes' : 'no'), to: 'Bool' },
    id: { name: 'id', fn: c => c, to: 'the colours' },
  };
  const ask = (F, i, probe) => HIDERS[F].show(HIDERS[F].map(PROBES[probe].fn, HIDERS[F].values[i]));
  const left = (F, i, probes) => HIDERS[F].values.map((_, j) => j).filter(j => probes.every(p => ask(F, j, p) === ask(F, i, p)));

  return { MAPS, flightCheck, flightCount, PRESETS, cat, act, out, flood, isId, squares, broken, count, lawful, HIDERS, PROBES, ask, left };
})();

(() => {
  if (!window.CatsUI) return;
  const L = window.CatsLogic4_2, { list, verdict, button, mount, register } = window.CatsUI;
  const marker = '<defs><marker id="mh" viewBox="0 0 10 10" refX="8" refY="5" markerWidth="8" markerHeight="8" markerUnits="userSpaceOnUse" orient="auto"><path d="M1,1 L9,5 L1,9" fill="none" stroke="context-stroke" stroke-width="1.5"/></marker></defs>';

  function flightMap(m, hot, marks) {
    let s = '';
    m.flights.forEach(([n, a, b], i) => {
      const [x1, y1] = m.at[a], [x2, y2] = m.at[b], cls = i === hot ? 'map hot' : 'map';
      if (a === b) { s += `<g class="${cls}"><path d="M${x1 - 12},${y1 - 22} C${x1 - 50},${y1 - 85} ${x1 + 50},${y1 - 85} ${x1 + 12},${y1 - 22}" marker-end="url(#mh)"/><text x="${x1 + 44}" y="${y1 - 52}">${n}</text></g>`; return; }
      const twin = m.flights.some(([, p, q], j) => j !== i && ((p === a && q === b) || (p === b && q === a))), l = Math.hypot(x2 - x1, y2 - y1), ux = (x2 - x1) / l, uy = (y2 - y1) / l;
      const back = m.flights.findIndex(([, p, q]) => p === a && q === b) !== i, bend = twin ? (back ? -34 : 34) : 0, nx = uy, ny = -ux, r1 = 30 * Math.abs(ux) + 20 * Math.abs(uy) + 4;
      const cx = (x1 + x2) / 2 + nx * bend, cy = (y1 + y2) / 2 + ny * bend, side = bend < 0 ? -1 : 1;
      s += `<g class="${cls}"><path d="M${x1 + ux * r1 + nx * bend * .3},${y1 + uy * r1 + ny * bend * .3} Q${cx},${cy} ${x2 - ux * r1 + nx * bend * .3},${y2 - uy * r1 + ny * bend * .3}" marker-end="url(#mh)"/><text x="${(x1 + x2) / 2 + nx * (bend / 2 + 14 * side)}" y="${(y1 + y2) / 2 + ny * (bend / 2 + 14 * side) + 5}">${n}</text></g>`;
    });
    m.cities.forEach((c, i) => {
      const [x, y] = m.at[i], tag = marks[i] ?? [];
      s += `<rect class="blob" x="${x - 30}" y="${y - 16}" width="60" height="32" rx="16"${tag.length ? ' style="stroke:var(--cat);stroke-width:2.5"' : ''}/><text x="${x}" y="${y + 5}" text-anchor="middle" style="font:14px var(--sans);fill:var(--ink)">${c}</text>`;
      if (tag.length) s += `<text x="${x}" y="${y + 33}" text-anchor="middle" style="font:italic 14px var(--serif);fill:var(--cat)">${tag.join(', ')}</text>`;
    });
    return `<svg viewBox="0 0 420 215" style="max-width:28rem;margin:auto" role="img" aria-label="The map. ${m.flights.map(([n, a, b]) => `Flight ${n} from ${m.cities[a]} to ${m.cities[b]}`).join('; ') || 'No flights'}.">${marker}${s}</svg>`;
  }

  register('x4_2-flights', root => {
    let which, from = 'E', fam;
    const load = n => { which = n; fam = { id: 0, s: 1, t: 1, v: 0 }; };
    load('Three flights');
    mount(root, () => {
      const m = L.MAPS[which], n = L.flightCount(m, from), none = from === 'E' && !m.flights.length;
      const row = (label, key, items) => `<div class="bar"><b>${label}</b> ${items.map((t, i) => button(t, fam[key] === i, `data-act="${key}:${i}"`)).join('')}</div>`;
      let body;
      if (none) body = `${flightMap(m, -1, {})}<p aria-live="polite">${verdict(false, '<b>There is no transformation.</b>')} The identity on E has to go to a flight, and F E is empty. The lemma agrees: there are as many transformations as elements of F E, and that is 0.</p>`;
      else if (from === 'V') body = `${row('id ↦', 'v', m.cities)}${flightMap(m, -1, { [fam.v]: ['id'] })}
<ul class="checks" aria-live="polite"><li>${verdict(true, `<b>Natural.</b> The only arrow out of V is the identity, so the picture C(V, –) is a single city without flights. You may put it on ${m.cities[fam.v]} or anywhere else, and no square can object.`)}</li>
<li>${n.families} families, ${n.natural} of them natural, and F V has ${m.cities.length} elements.</li></ul>`;
      else {
        const c = L.flightCheck(m, fam), ok = c.s.ok && c.t.ok, marks = {};
        (marks[fam.s] ??= []).push('s'); (marks[fam.t] ??= []).push('t');
        const f = m.flights[fam.id], say = (k, word) => verdict(c[k].ok, `Square of ${k}: flight ${f[0]} ${word} ${m.cities[c[k].want]}, and you sent ${k} to ${m.cities[fam[k]]}.`);
        body = `${row('id ↦ flight', 'id', m.flights.map(q => q[0]))}${row('s ↦', 's', m.cities)}${row('t ↦', 't', m.cities)}${flightMap(m, fam.id, marks)}
<ul class="checks" aria-live="polite"><li>${say('s', 'departs from')}</li><li>${say('t', 'arrives in')}</li>
<li>${ok ? `<b>Natural.</b> Your family places the pattern exactly on flight ${f[0]}.${c.s.want === c.t.want ? ' Both ends of the pattern land on the same city. That is allowed: a transformation may glue.' : ''}` : '<b>Not natural.</b> The flight and its ends have come apart. Can you repair it without changing the flight? In how many ways?'}</li>
<li>${n.families} families in total, ${n.natural} of them natural, and F E has ${m.flights.length} elements.</li></ul>
<div class="bar">${button('Repair s and t', null, 'data-act="fix:0"')}</div>`;
      }
      return `<h4>Put the pattern on the map</h4>
<p>F is a map of flights. You build a family of functions from a hom-functor to F, by saying where each arrow goes.</p>
<div class="bar"><b>F</b> ${Object.keys(L.MAPS).map(k => button(k, k === which, `data-act="load:${k}"`)).join('')}</div>
<div class="bar"><b>From</b> ${button('C(E, –) = {id, s, t}', from === 'E', 'data-act="from:E"')}${button('C(V, –) = {id}', from === 'V', 'data-act="from:V"')}</div>${body}`;
    }, d => {
      const [k, v] = (d.act ?? '').split(/:(.*)/);
      if (k === 'load') load(v); else if (k === 'from') from = v;
      else if (k === 'fix') { const f = L.MAPS[which].flights[fam.id]; fam.s = f[1]; fam.t = f[2]; }
      else if (k in fam) fam[k] = +v; else return false;
    });
  });

  register('x4_2-flood', root => {
    let name, a, fam;
    const start = q => { fam = L.PRESETS[name].sets[a].length ? L.flood(name, a, q) : null; };
    const load = n => { name = n; a = L.PRESETS[n].a; start(0); };
    load('A chain');
    const nice = n => (L.isId(n) ? 'id' : n);
    mount(root, () => {
      const P = L.PRESETS[name], hs = L.out(name, a), n = L.count(name, a), S = P.sets, me = 'id' + a;
      const head = `<h4>Choose one value, and watch it spread</h4>
<p>Choose the value at the identity. All other values are computed from it. After that you may change any value by hand and see which squares break.</p>
<div class="bar">${Object.keys(L.PRESETS).map(k => button(k, k === name, `data-act="load:${k}"`)).join('')}</div>
${P.objects.length > 1 ? `<div class="bar"><b>Hom-functor out of</b> ${P.objects.map(([o]) => button(o, o === a, `data-act="a:${o}"`)).join('')}</div>` : ''}
<div class="table"><table><tr><th>Arrow</th><th>F does this with it</th></tr>${P.arrows.map(([f, x, y]) => `<tr><td>${f} : ${x} → ${y}</td><td>${S[x].map((v, i) => `${v} ↦ ${S[y][P.maps[f][i]]}`).join(', ') || `nothing to do, F ${x} is empty`}</td></tr>`).join('')}</table></div>`;
      if (!fam) return `${head}<p aria-live="polite">${verdict(false, `<b>No transformation, and not even a family.</b> The identity on ${a} needs a value in F ${a}, and F ${a} is empty. So C(${a}, –) has no transformation to F, although F ${P.objects.at(-1)[0]} has elements. The lemma counts correctly: 0.`)}</p>`;
      const bad = L.broken(name, a, fam), q = fam[me], fl = L.flood(name, a, q);
      const rows = hs.map(h => `<tr><td>${nice(h.name)} ∈ C(${a}, ${h.to})</td><td><div class="bar" style="margin:0">${S[h.to].map((v, i) => button(v, fam[h.name] === i, `data-act="set:${h.name}:${i}"`)).join('')}</div></td><td>${h.name === me ? 'your choice, q' : `F ${nice(h.name)} (q) = ${S[h.to][fl[h.name]]} ${fam[h.name] === fl[h.name] ? '<span class="ok">✓</span>' : '<span class="no">✗ you changed it</span>'}`}</td></tr>`).join('');
      const far = P.objects.map(o => o[0]).filter(o => !hs.some(h => h.to === o));
      return `${head}
<div class="table"><table><tr><th>Element of the hom-functor</th><th>α sends it to</th><th>What q demands</th></tr>${rows}</table></div>
<ul class="checks" aria-live="polite">
<li>${verdict(!bad.length, bad.length ? `<b>Not natural.</b> ${bad.map(({ g, h, gh }) => { const y = L.cat(name).get(g).to; return `Square of ${g} at ${nice(h)}: α(${g} ∘ ${nice(h)}) = α(${nice(gh)}) is ${S[y][fam[gh]]}, but F ${g} makes ${S[y][L.act(name, g, fam[h])]} out of α(${nice(h)}).`; }).join(' ')}` : `<b>Natural.</b> ${L.squares(name, a).length ? `All ${L.squares(name, a).length === 1 ? 'the 1 equation holds' : `${L.squares(name, a).length} equations hold`}, one for each arrow g (except identities) and each element h that g can act on.` : 'There is no square to check, because only identities start here.'}`)}</li>
${bad.length ? '<li>Every repair that keeps q leads back to the values in the last column.</li>' : ''}
${far.length ? `<li>There is no arrow from ${a} to ${list(far)}, so the component there is the function out of the empty set. It exists once, and there is nothing to choose.</li>` : ''}
<li>${n.families} ${n.families === 1 ? 'family' : 'families'}, ${n.natural} of them natural. F ${a} has ${S[a].length} element${S[a].length === 1 ? '' : 's'}.</li></ul>
<div class="bar">${button('Spread q again', null, 'data-act="flood"')}</div>`;
    }, d => {
      const [k, v, w] = (d.act ?? '').split(':');
      if (k === 'load') load(v); else if (k === 'a') { a = v; start(0); }
      else if (k === 'flood') start(fam['id' + a]);
      else if (k === 'set') { const natural = !L.broken(name, a, fam).length; if (v === 'id' + a && natural) start(+w); else fam[v] = +w; } else return false;
    });
  });

  register('x4_2-box', root => {
    let F = 'list', secret = 7, asked = [], open = false;
    const fresh = () => { secret = Math.floor(Math.random() * L.HIDERS[F].values.length); asked = []; open = false; };
    mount(root, () => {
      const H = L.HIDERS[F], rest = L.left(F, secret, asked), one = rest.length === 1, all = H.values.length;
      const others = Object.keys(L.PROBES).filter(p => p !== 'id'), blind = L.left(F, secret, others).length;
      const say = !asked.length ? `Nothing asked yet. The hidden value is one of ${all} (${H.note}).`
        : one ? `<b>Only one value is left: ${H.show(H.values[secret])}.</b> ${asked.includes('id') ? 'The question id shows the hidden value itself, so one question was enough. Every other answer can be computed from it.' : 'You got there without id. For this value the other questions happened to be enough.'}`
          : `${rest.length} of ${all} values still fit all answers: ${rest.map(j => H.show(H.values[j])).join('; ')}.${asked.length === others.length && !asked.includes('id') ? ' All other questions are used up. They all treat green and blue alike, and what is glued cannot be told apart.' : ''}`;
      return `<h4>Question the box</h4>
<p>A box is a polymorphic function <code>(x : Type) → (A → x) → F x</code>, where A has the values red, green and blue. You may choose x and a function k : A → x, and the box answers with an F x. Find out what is hidden.</p>
<div class="bar"><b>F x is</b> ${Object.entries(L.HIDERS).map(([k, h]) => button(h.name, k === F, `data-act="F:${k}"`)).join('')}</div>
<div class="bar"><b>Ask with k =</b> ${Object.entries(L.PROBES).map(([k, p]) => button(p.name, asked.includes(k), `data-act="ask:${k}"`)).join('')}</div>
<div class="table"><table><tr><th>x</th><th>k</th><th>The box answers</th></tr>${asked.map(p => `<tr><td>${L.PROBES[p].to}</td><td>${L.PROBES[p].name}</td><td>${L.ask(F, secret, p)}</td></tr>`).join('') || '<tr><td>…</td><td>…</td><td>…</td></tr>'}</table></div>
<p aria-live="polite">${say}</p>${open ? `<p>Hidden is ${H.show(H.values[secret])}. The three questions other than id would have left ${blind} ${blind === 1 ? 'value' : 'values'}.</p>` : ''}
<div class="bar">${button('Open the box', null, 'data-act="open"')}${button('New box', null, 'data-act="new"')}</div>`;
    }, d => {
      const [k, v] = (d.act ?? '').split(':');
      if (k === 'F') { F = v; fresh(); } else if (k === 'ask') { asked = asked.includes(v) ? asked.filter(p => p !== v) : [...asked, v]; }
      else if (k === 'open') open = true; else if (k === 'new') fresh(); else return false;
    });
  });
})();
