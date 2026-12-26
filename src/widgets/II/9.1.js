// Lecture II 9.1. CatsLogic9_1 is pure and tested in test/II/9.1.test.mjs; the rest draws it.
window.CatsLogic9_1 = (() => {
  const range = n => Array.from({ length: n }, (_, i) => i);

  /* ---------- A record in a record in a record ---------- */
  // A record is { type, fields: { name: value } }; every other value is a leaf.
  const rec = (type, fields) => ({ type, fields });
  const ADA = rec('Person', { name: 'Ada', address: rec('Address', { street: rec('Street', { name: 'Elm Road', number: 7 }), city: 'Graz' }) });
  const STREETS = [rec('Street', { name: 'Oak Lane', number: 3 }), rec('Street', { name: 'Hill Street', number: 21 })];
  const NEW = {
    'name': ['Ada Lovelace', 'Bea'],
    'address': [rec('Address', { street: STREETS[0], city: 'Oslo' }), rec('Address', { street: STREETS[1], city: 'Linz' })],
    'address.city': ['Linz', 'Oslo'], 'address.street': STREETS,
    'address.street.name': ['Elm Street', 'Oak Lane'], 'address.street.number': [8, 9],
  };
  const parts = path => (path ? path.split('.') : []);
  const get = (v, path) => parts(path).reduce((r, f) => r.fields[f], v);
  // Rebuilds the records on the path and reuses everything else, as a lens does.
  const set = (v, path, w) => {
    const [f, ...more] = parts(path);
    return f === undefined ? w : rec(v.type, { ...v.fields, [f]: set(v.fields[f], more.join('.'), w) });
  };
  const paths = (v, at = '') => [at, ...(v.fields ? Object.keys(v.fields).flatMap(f => paths(v.fields[f], at ? `${at}.${f}` : f)) : [])];
  const shared = (path) => { const n = set(ADA, path, NEW[path][0]); return paths(ADA).filter(p => !p.startsWith(path) && get(ADA, p) === get(n, p) && !path.startsWith(p + '.')); };
  const show = v => (v.fields ? `{ ${Object.values(v.fields).map(show).join(', ')} }` : typeof v === 'number' ? String(v) : `"${v}"`);
  // The update written out: every record on the path lists all its fields.
  const byHand = path => {
    const go = (v, at, rest, pad) => {
      if (!rest.length) return 'new';
      const [f, ...more] = rest, gap = ' '.repeat(pad + 2);
      const field = g => (g !== f ? `${g} := ${at}.${g}` : more.length ? `${g} :=\n${gap}  ${go(v.fields[g], `${at}.${g}`, more, pad + 4)}` : `${g} := new`);
      return `{ ${Object.keys(v.fields).map(field).join(`,\n${gap}`)} }`;
    };
    return go(ADA, 'p', parts(path), 0);
  };
  const LENS = { 'name': 'nameL', 'address': 'addressL', 'address.city': 'cityL', 'address.street': 'streetL', 'address.street.name': 'streetNameL', 'address.street.number': 'numberL' };
  const prefixes = path => parts(path).map((_, i, a) => a.slice(0, i + 1).join('.'));
  const byLens = path => prefixes(path).map(p => LENS[p]).join(' ⋙ ');

  /* ---------- The laws, on six lamps ---------- */
  // State i: colour i < 3 ? red : blue, brightness i % 3 + 1. set[s][a] is the new state.
  const lamp = (c, b) => 3 * c + b - 1, colour = s => (s < 3 ? 0 : 1), bright = s => s % 3 + 1;
  const table = f => range(6).map(s => [0, 1].map(a => f(colour(s), bright(s), a)));
  const SETS = {
    'Keeps the brightness': table((c, b, a) => lamp(a, b)),
    'Starts again at 1': table((c, b, a) => lamp(a, 1)),
    'Does nothing': table((c, b) => lamp(c, b)),
    'Brighter at each change': table((c, b, a) => lamp(a, a === c ? b : Math.min(b + 1, 3))),
    'Bright turns into dim': table((c, b, a) => lamp(a, a === c ? b : 4 - b)),
  };
  const laws = set => {
    const S = range(6), A = [0, 1];
    const pick = (all, bad) => ({ total: all.length, bad: all.filter(bad) });
    return {
      getPut: pick(S.map(s => [s]), ([s]) => set[s][colour(s)] !== s),
      putGet: pick(S.flatMap(s => A.map(a => [s, a])), ([s, a]) => colour(set[s][a]) !== a),
      putPut: pick(S.flatMap(s => A.flatMap(a => A.map(b => [s, a, b]))), ([s, a, b]) => set[set[s][a]][b] !== set[s][b]),
    };
  };
  const lawful = set => Object.values(laws(set)).every(l => !l.bad.length);
  // For a lawful set: the pairs (red lamp, blue lamp) that are turned into each other.
  const rests = set => [0, 1, 2].map(s => [s, set[s][1]]);

  /* ---------- Can this getter become a lens? ---------- */
  const PARTS = {
    'Remainder by 2': { k: 2, f: [0, 1, 0, 1, 0, 1] }, 'Remainder by 3': { k: 3, f: [0, 1, 2, 0, 1, 2] },
    'Is it 0?': { k: 2, f: [1, 0, 0, 0, 0, 0] }, 'Is it at least 3?': { k: 2, f: [0, 0, 0, 1, 1, 1] },
    'Always the same': { k: 1, f: [0, 0, 0, 0, 0, 0] },
  };
  const fibres = (f, k) => range(k).map(a => range(f.length).filter(s => f[s] === a));
  const fact = n => (n < 2 ? 1 : n * fact(n - 1));
  const lensCount = (f, k) => { const F = fibres(f, k), n = F[0].length; return F.every(x => x.length === n) ? fact(n) ** (k - 1) : 0; };
  const nth = (xs, i) => { const pool = [...xs], out = []; while (pool.length) { const n = fact(pool.length - 1); out.push(...pool.splice(Math.floor(i / n), 1)); i %= n; } return out; };
  // Lens number i as a grid: one row for each rest, one column for each focus.
  const grid = (f, k, i) => {
    const F = fibres(f, k), n = fact(F[0].length);
    const cols = F.map((x, a) => { if (!a) return x; const r = i % n; i = Math.floor(i / n); return nth(x, r); });
    return F[0].map((_, r) => cols.map(c => c[r]));
  };
  const gridSet = (g, s, a) => g.find(row => row.includes(s))[a];
  // Every lawful setter for a small getter, found by trying all tables (used by the tests).
  const bruteLenses = (f, k) => {
    const n = f.length, S = range(n), A = range(k);
    let count = 0;
    for (let c = 0; c < n ** (n * k); c++) {
      let r = c; const set = S.map(() => A.map(() => { const v = r % n; r = Math.floor(r / n); return v; }));
      if (S.every(s => set[s][f[s]] === s && A.every(a => f[set[s][a]] === a && A.every(b => set[set[s][a]][b] === set[s][b])))) count++;
    }
    return count;
  };

  /* ---------- One lens, many functors ---------- */
  const T = (F, x) => ({ id: x, const: `Const Nat ${x}`, option: `Option ${x}`, list: `List ${x}`, log: `${x} × String` }[F]);
  const FUNCTORS = {
    id: { name: 'Identity', map: (f, v) => f(v), show: (sh, v) => sh(v), handlers: { '+ 2': n => n + 2, 'always 8': () => 8 } },
    const: { name: 'Const Nat', map: (f, v) => v, show: (sh, v) => String(v), handlers: { 'id': n => n, 'double it': n => 2 * n } },
    option: { name: 'Option', map: (f, v) => v.map(f), show: (sh, v) => (v.length ? `some ${sh(v[0])}` : 'none'), handlers: { '− 10, if possible': n => (n >= 10 ? [n - 10] : []), 'some (n + 2)': n => [n + 2] } },
    list: { name: 'List', map: (f, v) => v.map(f), show: (sh, v) => `[${v.map(sh).join(', ')}]`, handlers: { 'both neighbours': n => [n - 2, n + 2], 'no candidates': () => [] } },
    log: { name: 'With a log', map: (f, [v, w]) => [f(v), w], show: (sh, [v, w]) => `(${sh(v)}, "${w}")`, handlers: { '+ 2, and say so': n => [n + 2, `was ${n}`], 'change nothing, complain': n => [n, 'locked'] } },
  };
  const HOUSE = 'address.street.number';
  // The walk down with get, the handler, and the walk up with map (set _).
  const walk = (F, handler, number) => {
    const person = set(ADA, HOUSE, number), at = ['', ...prefixes(HOUSE)], G = FUNCTORS[F];
    const down = at.map(p => get(person, p));
    let v = G.handlers[handler](number);
    const up = [{ type: T(F, 'Nat'), text: G.show(show, v) }];
    for (let i = at.length - 2; i >= 0; i--) {
      const field = parts(HOUSE)[i], whole = down[i];
      v = G.map(x => set(whole, field, x), v);
      up.unshift({ type: T(F, whole.type), text: G.show(show, v) });
    }
    return { down: down.map(show), up, result: v };
  };

  /* ---------- How often is a record opened? (exercise) ---------- */
  // A chain of n field lenses that count their reads and writes; bracketed to the left or to the right.
  const cost = (n, left, use) => {
    const c = { reads: 0, writes: 0 };
    const field = { get: s => (c.reads++, s.in), set: (s, a) => (c.writes++, { in: a }) };
    const comp = (l, m) => ({ get: s => m.get(l.get(s)), set: (s, b) => l.set(s, m.set(l.get(s), b)) });
    const all = Array(n).fill(field), lens = left ? all.reduce((l, m) => comp(l, m)) : all.reduceRight((m, l) => comp(l, m));
    let s = 0; for (const _ of all) s = { in: s };
    if (use === 'set') lens.set(s, 1); else if (use === 'over') lens.set(s, lens.get(s) + 1);
    else { const lift = l => k => t => { const v = k(l.get(t)); return l.set(t, v); }; all.reduceRight((k, l) => lift(l)(k), x => x + 1)(s); }
    return c;
  };

  return { ADA, NEW, get, set, paths, shared, show, byHand, byLens, parts, prefixes, lamp, colour, bright, SETS, laws, lawful, rests, PARTS, fibres, fact, lensCount, grid, gridSet, bruteLenses, FUNCTORS, walk, cost };
})();

(() => {
  if (!window.CatsUI) return;
  const L = window.CatsLogic9_1, { list, verdict, button, mount, register } = window.CatsUI;
  const code = s => `<code>${s}</code>`;

  register('x9_1-path', root => {
    let path = 'address.street.number', choice = 0;
    // Where the nodes are drawn, and what they are called.
    const AT = { '': [210, 26], 'name': [70, 92], 'address': [300, 92], 'address.street': [190, 158], 'address.city': [385, 158], 'address.street.name': [90, 224], 'address.street.number': [285, 224] };
    const nice = p => (p === '' ? 'person' : p === 'address.street.name' ? 'street name' : L.parts(p).at(-1));
    const text = v => (v.fields ? `${v.type} …` : String(v));
    mount(root, () => {
      const old = L.ADA, fresh = L.NEW[path][choice], now = L.set(old, path, fresh), on = ['', ...L.prefixes(path)], sh = L.shared(path);
      const inside = L.paths(old).filter(p => p.startsWith(path + '.'));
      let s = '';
      for (const [p, [x, y]] of Object.entries(AT)) if (p) {
        const [a, b] = AT[L.parts(p).slice(0, -1).join('.')];
        s += `<g class="map ${on.includes(p) ? 'hot' : ''}"><path d="M${a},${b + 19} L${x},${y - 21}"/></g>`;
      }
      for (const [p, [x, y]] of Object.entries(AT)) {
        const hot = on.includes(p), v = L.get(now, p), can = p !== '';
        s += `<g class="map${hot ? ' hot' : ''}"${can ? ` role="button" tabindex="0" aria-pressed="${p === path}" aria-label="focus on ${nice(p)}" data-act="go:${p}"` : ''}><rect x="${x - 58}" y="${y - 20}" width="116" height="40" rx="9" style="fill:var(--${p === path ? 'cat-bg' : 'bg'});stroke:var(--${hot ? 'cat' : 'line'});stroke-width:${hot ? 2.4 : 1.3}${hot ? '' : ';stroke-dasharray:4 3'}"/><text x="${x}" y="${y - 3}" style="font:12px var(--sans);fill:var(--soft)">${nice(p)}</text><text x="${x}" y="${y + 13}" style="font:13px var(--sans)">${text(v)}</text></g>`;
      }
      return `<h4>Change one part of a person</h4>
<p>Click the part that you want to change. Then choose its new value.</p>
<svg viewBox="0 0 455 250" style="max-width:32rem;margin:auto" role="group" aria-label="The person as a tree of records">${s}</svg>
<div class="bar"><b>New ${nice(path)}</b> ${L.NEW[path].map((v, i) => button(v.fields ? L.show(v).replaceAll('"', '') : v, i === choice, `data-act="new:${i}"`)).join('')}</div>
<div class="cols" style="grid-template-columns:repeat(auto-fit,minmax(min(100%,16rem),1fr))"><div><b>By hand</b><pre tabindex="0"><code>fun p new =&gt;
${L.byHand(path)}</code></pre></div><div><b>With lenses</b><pre tabindex="0"><code>(${L.byLens(path).replaceAll(' ⋙ ', '\n  ⋙ ')}).set</code></pre></div></div>
<ul class="checks" aria-live="polite">
<li><b>Built new</b> (solid frame): ${list(on.map(nice))}. ${path === 'address' || path === 'address.street' ? `The new ${nice(path)} brings its own ${list(inside.map(nice))}.` : 'These are the records on the way from the top to the part, and the part itself.'}</li>
<li><b>Taken from the old person</b> (dashed frame, unchanged): ${list(sh.map(nice))}.</li>
<li>The old person still exists: ${code(L.show(old))}</li><li>The new one: ${code(L.show(now))}</li></ul>`;
    }, d => {
      const [k, v] = (d.act ?? '').split(/:(.*)/);
      if (k === 'go') { path = v; choice = 0; } else if (k === 'new') choice = +v; else return false;
    });
  });

  register('x9_1-laws', root => {
    let set, which;
    const load = n => { which = n; set = structuredClone(L.SETS[n]); };
    load('Keeps the brightness');
    const C = ['red', 'blue'], nm = s => `${C[L.colour(s)]} ${L.bright(s)}`;
    const dot = s => `<span aria-hidden="true" style="display:inline-block;width:.8em;height:.8em;border-radius:50%;background:${s < 3 ? '#d2453a' : '#4a6fe0'};opacity:${.25 + .25 * L.bright(s)};margin-right:.3em"></span>`;
    const draw = mount(root, () => {
      const r = L.laws(set), ok = L.lawful(set), broken = Object.values(r).filter(l => l.bad.length).length;
      const rows = set.map((row, s) => `<tr><th scope="row">${dot(s)}${nm(s)}</th>${row.map((t, a) => `<td><select data-cell="${s},${a}" aria-label="set (${nm(s)}) ${C[a]}">${set.map((_, u) => `<option value="${u}"${u === t ? ' selected' : ''}>${nm(u)}</option>`).join('')}</select></td>`).join('')}</tr>`).join('');
      const g = r.getPut.bad[0], p = r.putGet.bad[0], q = r.putPut.bad[0];
      const some = l => `Fails in ${l.bad.length} of ${l.total} cases.`;
      const mirror = L.rests(set).every(([a, b]) => L.bright(a) === L.bright(b));
      return `<h4>Break the laws, one at a time</h4>
<p>A lamp is red or blue and has brightness 1, 2 or 3. The focus is the colour: <code>get</code> reads it. The table is <code>set</code>, and you may change every entry.</p>
<div class="bar">${Object.keys(L.SETS).map(k => button(k, k === which, `data-act="load:${k}"`)).join('')}</div>
<div class="table"><table><tr><th>Lamp s</th><th>set s red</th><th>set s blue</th></tr>${rows}</table></div>
<ul class="checks" aria-live="polite">
<li>${verdict(!g, `<b>GetPut.</b> ${g ? `${some(r.getPut)} The lamp ${nm(g[0])} is ${C[L.colour(g[0])]}. Set it to ${C[L.colour(g[0])]}, the colour it has: you get ${nm(set[g[0]][L.colour(g[0])])}.` : 'Setting the colour that the lamp already has changes nothing.'}`)}</li>
<li>${verdict(!p, `<b>PutGet.</b> ${p ? `${some(r.putGet)} Set ${nm(p[0])} to ${C[p[1]]}: you get ${nm(set[p[0]][p[1]])}, which is not ${C[p[1]]}.` : 'After setting a colour, you read that colour.'}`)}</li>
<li>${verdict(!q, `<b>PutPut.</b> ${q ? `${some(r.putPut)} Start with ${nm(q[0])}. First ${C[q[1]]}, then ${C[q[2]]}: ${nm(set[q[0]][q[1]])}, then ${nm(set[set[q[0]][q[1]]][q[2]])}. Going to ${C[q[2]]} directly gives ${nm(set[q[0]][q[2]])}.` : 'Of two settings only the last one counts.'}`)}</li></ul>
${ok ? `<p><b>Lawful. So the six lamps form a grid</b>, with the focus as the column and the rest as the row. <code>set</code> moves along a row.</p>
<div class="table"><table class="grid-table"><tr><th></th><th>red</th><th>blue</th></tr>${L.rests(set).map((row, i) => `<tr><th>rest ${'ABC'[i]}</th>${row.map(s => `<td>${dot(s)}${nm(s)}</td>`).join('')}</tr>`).join('')}</table></div>
<p>${mirror ? 'Here the rest is the brightness.' : 'The brightness changes together with the colour, and still no law is broken. The rest is not the brightness but the row. Something is kept, though no field shows it.'} With this <code>get</code>, 6 of the 6<sup>12</sup> possible tables are lawful: one for each way to match the red lamps with the blue ones.</p>`
        : `<p>${broken === 1 ? 'Exactly one law is broken. The other two do not notice, so none of them could replace it.' : `${broken} laws are broken.`} There is no grid of focus and rest in which this <code>set</code> would move along the rows.</p>`}`;
    }, d => { if (d.act) load(d.act.slice(5)); else return false; });
    root.addEventListener('change', e => {
      const [s, a] = e.target.dataset.cell.split(',').map(Number);
      set[s][a] = +e.target.value; which = Object.keys(L.SETS).find(k => JSON.stringify(L.SETS[k]) === JSON.stringify(set)) ?? null;
      const at = e.target.dataset.cell; draw(); root.querySelector(`[data-cell="${at}"]`).focus({ preventScroll: true });
    });
  });

  register('x9_1-split', root => {
    let f, k, which, i, from, to;
    const load = n => { which = n; ({ k, f } = structuredClone(L.PARTS[n])); i = 0; from = 0; to = k - 1; };
    load('Remainder by 2');
    const A = ['a', 'b', 'c'];
    mount(root, () => {
      const F = L.fibres(f, k), n = L.lensCount(f, k), names = A.slice(0, k);
      let body;
      if (!n) {
        const empty = F.findIndex(x => !x.length), big = F.reduce((m, x, a) => (x.length > F[m].length ? a : m), 0), small = F.reduce((m, x, a) => (x.length < F[m].length ? a : m), 0);
        body = empty >= 0
          ? `<p aria-live="polite">${verdict(false, `<b>No lawful <code>set</code> exists.</b> Nothing reads as ${A[empty]}. But PutGet demands that <code>set 0 ${A[empty]}</code> is something that reads as ${A[empty]}.`)} (If you want only the values that occur, choose a smaller number of values.)</p>`
          : `<p aria-live="polite">${verdict(false, `<b>No lawful <code>set</code> exists.</b> Take the ${F[big].length} numbers that read as ${A[big]}, and set each of them to ${A[small]}. Only ${F[small].length === 1 ? 'one number reads' : `${F[small].length} numbers read`} as ${A[small]}, so two of the ${F[big].length} become the same. Set back to ${A[big]}, they would have to become different again.`)}</p>`;
      } else {
        const g = L.grid(f, k, i), t = L.gridSet(g, from, to);
        body = `<p aria-live="polite">${verdict(true, `<b>${n === 1 ? 'Exactly one lawful <code>set</code> exists.' : `${n} lawful <code>set</code>s exist.`}</b> ${k === 1 ? 'There is only one value to set, and by GetPut it changes nothing. The rest is the whole number.' : F[0].length === 1 ? 'Each column has a single entry, so there is only one row. The rest has one element: this lens is an isomorphism.' : 'Each one matches the columns with each other. This one has these rows:'}`)}</p>
<div class="table"><table class="grid-table"><tr><th></th>${names.map(a => `<th>${a}</th>`).join('')}</tr>${g.map((row, r) => `<tr><th>rest ${r + 1}</th>${row.map(s => `<td class="${s === from || s === t ? 'hot' : ''}">${s}</td>`).join('')}</tr>`).join('')}</table></div>
${n > 1 ? `<div class="bar">${button('Another set', null, 'data-act="next"')} <span>number ${i + 1} of ${n}</span></div>` : ''}
<div class="bar"><b>Try</b> ${button('other number', null, 'data-act="from"')} ${k > 1 ? button('other value', null, 'data-act="to"') : ''} <span><code>set ${from} ${A[to]} = ${t}</code>${t === from ? ', because it reads so already' : `, in the same row as ${from}`}</span></div>`;
      }
      return `<h4>Can this getter become a lens?</h4>
<p>The wholes are the numbers 0 to 5. A getter sorts them into columns by what it reads. Click a number to move it to the next column.</p>
<div class="bar">${Object.keys(L.PARTS).map(p => button(p, p === which, `data-act="load:${p}"`)).join('')}</div>
<div class="bar"><b>Values to read</b> ${[1, 2, 3].map(m => button(m, m === k, `data-act="k:${m}"`)).join('')}</div>
<div class="cols" style="grid-template-columns:repeat(${k},minmax(0,1fr))">${F.map((x, a) => `<div><b>reads ${A[a]}</b><div class="bar" style="min-height:2.4rem">${x.map(s => button(s, null, `data-act="move:${s}" aria-label="move ${s}, which reads ${A[a]}"`)).join('') || 'nothing'}</div></div>`).join('')}</div>${body}`;
    }, d => {
      const [c, v] = (d.act ?? '').split(/:(.*)/);
      if (c === 'load') load(v);
      else if (c === 'k') { k = +v; f = f.map(a => a % k); which = null; i = 0; to = k - 1; }
      else if (c === 'move') { f[v] = (f[v] + 1) % k; which = null; i = 0; }
      else if (c === 'next') i = (i + 1) % L.lensCount(f, k);
      else if (c === 'from') from = (from + 1) % 6; else if (c === 'to') to = (to + 1) % k;
      else return false;
      which ??= Object.keys(L.PARTS).find(p => L.PARTS[p].k === k && L.PARTS[p].f.join() === f.join()) ?? null;
    });
  });

  register('x9_1-functor', root => {
    let F = 'id', h = '+ 2', number = 7;
    const SAY = {
      id: n => `Nothing is wrapped around the values, so <code>map (set s)</code> is just <code>set s</code>. ${h === 'always 8' ? 'The handler ignores the old number. This is <b>set</b>.' : 'This is <b>over</b>: the part is changed by a function.'}`,
      const: n => `<code>map</code> does nothing for this functor. So all three <code>set</code>s on the way up are ignored, and what the handler reported arrives at the top. The type says “Const Nat Person”, but what it contains is only a number. ${h === 'id' ? 'The handler reported the part itself. This is <b>get</b>.' : 'The handler reported twice the part. This is <b>get</b>, followed by doubling.'}`,
      option: (n, r) => (r.length ? 'The change succeeded, and <code>map</code> puts the new number back into its place. The result is a whole person, marked as a success.' : 'The change failed. <code>map</code> has nothing to work on, so there is no new person at all. Nobody had to write a test for this in the lens.'),
      list: (n, r) => (r.length ? `${r.length} candidates for the part become ${r.length} candidates for the whole. Everything outside the focus is the same in all of them.` : 'No candidate for the part, so no candidate for the whole.'),
      log: () => 'The message travels up unchanged, next to the person that is being rebuilt. This is an embellished function in the sense of the Kleisli category.',
    };
    mount(root, () => {
      const G = L.FUNCTORS[F], w = L.walk(F, h, number), at = ['person', 'address', 'street', 'number'], lens = ['addressL', 'streetL', 'numberL'];
      const rows = at.map((a, i) => `<tr><th scope="row">${a}</th><td>${w.down[i]}</td><td><code>${w.up[i].type}</code><br>${w.up[i].text}</td></tr>${i < 3 ? `<tr><td></td><td>↓ <code>${lens[i]}.get</code></td><td>↑ <code>map (${lens[i]}.set ${['p', 'a', 's'][i]})</code></td></tr>` : ''}`).join('');
      return `<h4>One lens, many functors</h4>
<p>The lens is <code>addressL ⋙ streetL ⋙ numberL</code>. Choose a functor F and a handler k : Nat → F Nat. Read the table down on the left, then up on the right.</p>
<div class="bar"><b>F</b> ${Object.entries(L.FUNCTORS).map(([k, v]) => button(v.name, k === F, `data-act="F:${k}"`)).join('')}</div>
<div class="bar"><b>k</b> ${Object.keys(G.handlers).map(k => button(k, k === h, `data-act="h:${k}"`)).join('')}</div>
<div class="bar"><b>House number</b> ${[7, 12].map(n => button(n, n === number, `data-act="n:${n}"`)).join('')}</div>
<div class="table"><table><tr><th></th><th>Down: read</th><th>Up: put back, inside F</th></tr>${rows}</table></div>
<p>At the bottom the handler turns ${number} into ${w.up[3].text}.</p>
<p aria-live="polite">${SAY[F](number, w.result)}</p>`;
    }, d => {
      const [k, v] = (d.act ?? '').split(/:(.*)/);
      if (k === 'F') { F = v; h = Object.keys(L.FUNCTORS[F].handlers)[0]; } else if (k === 'h') h = v; else if (k === 'n') number = +v; else return false;
    });
  });
})();
