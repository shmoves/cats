// Lecture II 8.2. CatsLogic8_2 is pure and tested in test/II/8.2.test.mjs; the rest draws it.
window.CatsLogic8_2 = (() => {
  /* ---------- One traversal for all trees ---------- */
  // A tree is { src, layer(kids as strings), kids, act(algebra, kid values) }. src is the part as text.
  const node = (src, name, args, kids = []) => ({ src, name, args, kids });

  // Every node is opened once and handed to the algebra once. "nested": children between the two. "phases": first open all, then combine all.
  const events = (tree, mode = 'nested') => {
    const out = [], open = [], comb = [];
    const go = (t, path) => {
      open.push({ type: 'open', path }); out.push(open.at(-1));
      t.kids.forEach((k, i) => go(k, [...path, i]));
      if (t.cut) return;
      comb.push({ type: 'alg', path }); out.push(comb.at(-1));
    };
    go(tree, []);
    return mode === 'nested' ? out : [...open, ...comb];
  };
  const at = (tree, path) => path.reduce((t, i) => t.kids[i], tree);
  const evaluate = (alg, t) => alg(t, t.kids.map(k => evaluate(alg, k)));
  // The largest number of nodes that are open and not yet combined.
  const peak = evs => { let n = 0, best = 0; for (const e of evs) { n += e.type === 'open' ? 1 : -1; best = Math.max(best, n); } return best; };
  const states = (tree, evs, k) => {
    const s = {};
    for (const e of evs.slice(0, k)) s[e.path.join('.')] = e.type === 'open' ? 'open' : 'done';
    return s;
  };

  /* ---------- Catamorphisms ---------- */
  const nat = n => (n ? node(String(n), 'succ', [], [nat(n - 1)]) : node('0', 'zero', []));
  const lst = es => (es.length ? node(`[${es.join(', ')}]`, 'cons', [es[0]], [lst(es.slice(1))]) : node('[]', 'nil', []));
  const num = n => node(String(n), 'num', [n]);
  const wrap = t => (t.kids.length ? `(${t.src})` : t.src);
  const bin = (name, op) => (l, r) => node(`${wrap(l)} ${op} ${wrap(r)}`, name, [], [l, r]);
  const add = bin('add', '+'), mul = bin('mul', '·');
  const str = v => (Array.isArray(v) ? `[${v.join(', ')}]` : typeof v === 'object' ? `(${v.p.join(', ')})` : typeof v === 'string' ? `"${v}"` : String(v));
  const insert = (e, es) => { const i = es.findIndex(x => x >= e); return i < 0 ? [...es, e] : [...es.slice(0, i), e, ...es.slice(i)]; };
  const byName = o => (t, v) => o[t.name](...t.args, ...v);
  const FAMILIES = {
    'Expressions': {
      first: '(2 + 3) · 4',
      values: { '(2 + 3) · 4': mul(add(num(2), num(3)), num(4)), '2 + (3 · 4)': add(num(2), mul(num(3), num(4))), '(1 + 1) · (1 + 1)': mul(add(num(1), num(1)), add(num(1), num(1))), '7': num(7) },
      algebras: {
        'value': { f: byName({ num: n => n, add: (l, r) => l + r, mul: (l, r) => l * r }), rows: ['num n ↦ n', 'add l r ↦ l + r', 'mul l r ↦ l · r'] },
        'depth': { f: byName({ num: () => 1, add: (l, r) => Math.max(l, r) + 1, mul: (l, r) => Math.max(l, r) + 1 }), rows: ['num n ↦ 1', 'add l r ↦ max l r + 1', 'mul l r ↦ max l r + 1'] },
        'text': { f: byName({ num: n => String(n), add: (l, r) => `(${l} + ${r})`, mul: (l, r) => `(${l} * ${r})` }), rows: ['num n ↦ "n"', 'add l r ↦ "(l + r)"', 'mul l r ↦ "(l * r)"'] },
      } },
    'Lists': {
      first: '[5, 1, 4]',
      values: { '[5, 1, 4]': lst([5, 1, 4]), '[1, 0, 1]': lst([1, 0, 1]), '[3]': lst([3]), '[]': lst([]) },
      algebras: {
        'sum': { f: byName({ nil: () => 0, cons: (e, a) => e + a }), rows: ['nil ↦ 0', 'cons e a ↦ e + a'] },
        'length': { f: byName({ nil: () => 0, cons: (e, a) => a + 1 }), rows: ['nil ↦ 0', 'cons e a ↦ a + 1'] },
        'binary, ones first': { f: byName({ nil: () => 0, cons: (e, a) => e + 2 * a }), rows: ['nil ↦ 0', 'cons e a ↦ e + 2 · a'] },
        'insert': { f: byName({ nil: () => [], cons: insert }), rows: ['nil ↦ []', 'cons e a ↦ insert e into the sorted list a'] },
      } },
    'Numbers': {
      first: '4',
      values: { '4': nat(4), '3': nat(3), '1': nat(1), '0': nat(0) },
      algebras: {
        'power of 2': { f: byName({ zero: () => 1, succ: a => 2 * a }), rows: ['zero ↦ 1', 'succ a ↦ 2 · a'] },
        'even?': { f: byName({ zero: () => true, succ: a => !a }), rows: ['zero ↦ true', 'succ a ↦ not a'] },
        'Fibonacci pair': { f: byName({ zero: () => ({ p: [0, 1] }), succ: ({ p: [a, b] }) => ({ p: [b, a + b] }) }), rows: ['zero ↦ (0, 1)', 'succ (a, b) ↦ (b, a + b)'] },
      } },
  };
  // The whole computation as one term: closed parts are "cata src", open ones "alg (layer …)", finished ones a value.
  const term = (tree, alg, st, path = []) => {
    const s = st[path.join('.')];
    if (s === 'done') return str(evaluate(alg, tree));
    if (s !== 'open') return `cata (${tree.src})`;
    return `alg (${[tree.name, ...tree.args, ...tree.kids.map((k, i) => { const x = term(k, alg, st, [...path, i]); return /^(cata|alg) /.test(x) ? `(${x})` : x; })].join(' ')})`;
  };

  /* ---------- Machines that make one step ---------- */
  const sieve = ns => (ns.length ? { out: ns[0], next: ns.slice(1).filter(n => n % ns[0]) } : null);
  const range = (a, b) => Array.from({ length: b - a + 1 }, (_, i) => a + i);
  const MACHINES = {
    'squares': { step: n => ({ out: n * n, next: n + 1 }), seeds: [0, 3, 10], rule: 'n ↦ cons (n · n) (n + 1)', endless: 'There is no case <code>nil</code> in this machine, so no seed can stop it.' },
    'countdown': { step: n => (n ? { out: n, next: n - 1 } : null), seeds: [3, 5, 0], rule: '0 ↦ nil, and n ↦ cons n (n − 1)' },
    'binary digits': { step: n => (n ? { out: n % 2, next: Math.floor(n / 2) } : null), seeds: [5, 6, 12, 0], rule: '0 ↦ nil, and n ↦ cons (n mod 2) (n / 2, rounded down)' },
    'decimals': { step: ([r, d]) => (r ? { out: Math.floor(10 * r / d), next: [10 * r % d, d] } : null), seeds: [[1, 4], [1, 3], [1, 7], [3, 8]], show: ([r, d]) => `${r}/${d}`, rule: '0/d ↦ nil, and r/d ↦ cons (10r / d, rounded down) (what remains / d)' },
    'sieve': { step: sieve, seeds: [range(2, 12), range(2, 20), [9, 3]], show: ns => `[${ns.join(', ')}]`, name: ns => (ns.length > 3 ? `[2 … ${ns.at(-1)}]` : `[${ns.join(', ')}]`), rule: '[] ↦ nil, and p :: ns ↦ cons p (ns without the multiples of p)' },
  };
  // Run up to max steps. end: "nil", "again" (a seed came back, at index back) or "open".
  const machine = (name, seed, max) => {
    const M = MACHINES[name], show = M.show ?? String, rows = [], seen = new Map();
    let x = seed;
    for (let k = 0; k < max; k++) {
      const key = show(x);
      if (seen.has(key)) return { rows, end: 'again', back: seen.get(key), seed: key };
      seen.set(key, k);
      const r = M.step(x);
      if (!r) return { rows: [...rows, { seed: key, out: null }], end: 'nil' };
      rows.push({ seed: key, out: r.out, next: show(r.next) });
      x = r.next;
    }
    return { rows, end: 'open', seed: show(x) };
  };

  /* ---------- Least and greatest fixed point on a graph ---------- */
  const GRAPHS = {
    'A loop with a way out': { n: 5, exits: [3], edges: [[0, 1], [1, 0], [1, 3], [2, 2], [0, 4]] },
    'Straight ahead': { n: 5, exits: [3], edges: [[0, 1], [1, 2], [2, 3], [4, 2]] },
    'Two traps': { n: 5, exits: [4], edges: [[0, 1], [1, 2], [2, 1], [3, 3], [3, 0]] },
  };
  const onward = (g, stop) => S => range(0, g.n - 1).filter(x => (stop && g.exits.includes(x)) || g.edges.some(([a, b]) => a === x && S.includes(b)));
  const iterate = (f, S) => { const out = [S]; for (;;) { const T = f(out.at(-1)); if (T.join() === out.at(-1).join()) return out; out.push(T); } };
  const fixpoints = (g, stop) => { const f = onward(g, stop); return { up: iterate(f, []), down: iterate(f, range(0, g.n - 1)) }; };

  /* ---------- Build, then consume ---------- */
  const merge = (a, b) => { const out = []; let i = 0, j = 0; while (i < a.length && j < b.length) out.push(a[i] <= b[j] ? a[i++] : b[j++]); return [...out, ...a.slice(i), ...b.slice(j)]; };
  const halves = xs => { const h = Math.ceil(xs.length / 2); return [xs.slice(0, h), xs.slice(h)]; };
  const SORTS = {
    'quicksort': { step: ([p, ...xs]) => (p === undefined ? ['done', [], []] : ['split', [p], [xs.filter(x => x < p), xs.filter(x => x >= p)]]), f: byName({ done: () => [], split: (p, l, r) => [...l, p, ...r] }), rule: '[] ↦ done, and p :: xs ↦ split (smaller than p) p (the others)', alg: 'done ↦ [], and split l p r ↦ l, then p, then r' },
    'merge sort': { step: xs => (xs.length < 2 ? ['small', xs, []] : ['two', [], halves(xs)]), f: byName({ small: (...x) => x, two: merge }), rule: 'at most one entry ↦ small, otherwise ↦ two (first half) (second half)', alg: 'small xs ↦ xs, and two l r ↦ merge l r' },
    'merge sort with a mistake': { step: xs => (xs.length < 1 ? ['small', xs, []] : ['two', [], halves(xs)]), f: byName({ small: (...x) => x, two: merge }), rule: 'no entry ↦ small, otherwise ↦ two (first half) (second half)', alg: 'small xs ↦ xs, and two l r ↦ merge l r' },
  };
  const LIMIT = 10;
  // Grows the tree of calls. If the way down does not end, the first path that is too long is cut off.
  const grow = (sort, xs, depth = 0) => {
    const [name, args, tasks] = SORTS[sort].step(xs), t = node(`[${xs.join(', ')}]`, name, args);
    if (depth >= LIMIT && tasks.length) return { ...t, cut: true };
    for (const y of tasks) { const k = grow(sort, y, depth + 1); t.kids.push(k); if (k.cut) { t.cut = true; break; } }
    return t;
  };
  const size = t => 1 + t.kids.reduce((n, k) => n + size(k), 0);

  return { events, at, evaluate, peak, states, FAMILIES, term, str, MACHINES, machine, GRAPHS, fixpoints, onward, SORTS, LIMIT, grow, size, nat, lst, range };
})();

(() => {
  if (!window.CatsUI) return;
  const L = window.CatsLogic8_2, { verdict, button, mount, register } = window.CatsUI;
  const pick = (kind, names, now) => names.map(n => button(n, n === now, `data-act="${kind}:${n}"`)).join('');
  const LETTERS = 'ABCDE';
  // The tree as an indented table. value(node) is the text of a finished part.
  const outline = (tree, st, hot, value, heads, word) => {
    const rows = [];
    const go = (t, path) => {
      const s = st[path.join('.')], here = path.join('.') === hot, shown = s ? [t.name, ...t.args, ...t.kids.map(() => '□'), ...(t.cut && t.kids.length < 2 && t.name === 'two' ? Array(2 - t.kids.length).fill('□') : [])].join(' ') : '';
      rows.push(`<tr${here ? ' style="background:var(--code)"' : ''}><td style="padding-left:${.7 + Math.min(path.length, 8) * .75}rem">${here ? '<b>▸</b> ' : ''}<code>${t.src}</code></td><td>${s ? `<code>${shown}</code>` : '<span style="color:var(--soft)">closed</span>'}</td><td>${s === 'done' ? `<b class="ok">${value(t)}</b>` : s ? word : ''}</td></tr>`);
      if (s) t.kids.forEach((k, i) => go(k, [...path, i]));
    };
    go(tree, []);
    return `<div class="table"><table><tr>${heads.map(h => `<th>${h}</th>`).join('')}</tr>${rows.join('')}</table></div>`;
  };
  const stepBar = (k, n) => `<div class="bar">${button('Start', null, `data-act="go:0"${k ? '' : ' disabled'}`)}${button('Back', null, `data-act="go:-"${k ? '' : ' disabled'}`)}${button('Next step', null, `data-act="go:+"${k < n ? '' : ' disabled'}`)}${button('To the end', null, `data-act="go:end"${k < n ? '' : ' disabled'}`)} <span>Step ${k} of ${n}</span></div>`;
  const move = (v, k, n) => (v === '+' ? Math.min(k + 1, n) : v === '-' ? Math.max(k - 1, 0) : v === 'end' ? n : 0);

  register('x8_2-cata', root => {
    let fam, val, alg, k = 0;
    const load = f => { fam = f; val = L.FAMILIES[f].first; alg = Object.keys(L.FAMILIES[f].algebras)[0]; k = 0; };
    load('Expressions');
    mount(root, () => {
      const F = L.FAMILIES[fam], t = F.values[val], A = F.algebras[alg], evs = L.events(t), st = L.states(t, evs, k), e = evs[k - 1], here = e && L.at(t, e.path);
      const v = x => L.str(L.evaluate(A.f, x)), n = evs.length / 2;
      const say = !e ? 'Nothing has happened yet. The whole value is closed, and we have to find <code>cata</code> of it.'
        : e.type === 'open' ? `<b>peel.</b> The top layer of <code>${here.src}</code> is <code>${here.name}</code>${here.kids.length ? `, with ${here.kids.length === 1 ? 'one part' : 'two parts'} inside. <b>map cata.</b> Now <code>cata</code> has to be found for ${here.kids.length === 1 ? 'this part' : 'each part'} first.` : '. It has no parts, so there is nothing to map over.'}`
          : `<b>alg.</b> The algebra gets the layer <code>${[here.name, ...here.args, ...here.kids.map(v)].join(' ')}</code> and answers <code>${v(here)}</code>.${here.kids.length ? ' It sees the values of the parts, and not the parts.' : ''}`;
      return `<h4>Run a catamorphism by hand</h4>
<p>Choose a value and an algebra. Then follow the formula: open a layer, treat the parts, combine.</p>
<div class="bar"><b>Kind</b> ${pick('fam', Object.keys(L.FAMILIES), fam)}</div>
<div class="bar"><b>Value</b> ${pick('val', Object.keys(F.values), val)}</div>
<div class="bar"><b>Algebra</b> ${pick('alg', Object.keys(F.algebras), alg)}</div>
<p>alg: ${A.rows.map(r => `<code>${r}</code>`).join(', ')}</p>
${stepBar(k, evs.length)}
${outline(t, st, e?.path.join('.'), v, ['Part', 'Its layer', 'cata of it'], 'waiting')}
<p>The whole computation now: <code>${L.term(t, A.f, st)}</code></p>
<div aria-live="polite"><p>${say}</p>${k === evs.length ? `<p>${verdict(true, `<b>Finished: ${v(t)}.</b>`)} The value is built from ${n} constructor${n === 1 ? '' : 's'}. ${n === 1 ? 'It' : 'Each'} was opened once, and the algebra was called ${n} time${n === 1 ? '' : 's'}. Choose another algebra: the steps stay the same, and only the last column changes.</p>` : ''}</div>`;
    }, d => {
      const [a, v] = (d.act ?? '').split(/:(.*)/);
      if (a === 'fam') load(v); else if (a === 'val') { val = v; k = 0; } else if (a === 'alg') alg = v;
      else if (a === 'go') k = move(v, k, L.events(L.FAMILIES[fam].values[val]).length); else return false;
    });
  });

  register('x8_2-ana', root => {
    const MAX = 12;
    let name, seed, k;
    const load = n => { name = n; seed = 0; k = 1; };
    load('decimals');
    mount(root, () => {
      const M = L.MACHINES[name], show = M.show ?? String, label = M.name ?? show, full = L.machine(name, M.seeds[seed], MAX), r = L.machine(name, M.seeds[seed], k), over = k >= full.rows.length && full.end !== 'open';
      const last = over ? full : r, rows = r.rows, outs = rows.filter(x => x.out !== null).map(x => x.out), stop = k >= MAX || over;
      const text = last.end === 'nil' ? `<p>${verdict(true, '<b>The machine has stopped.</b>')} The result is the finite list [${outs.join(', ')}]. For this seed the machine could just as well have built an ordinary list.</p>`
        : last.end === 'again' ? `<p>${verdict(true, `<b>The seed ${last.seed} has been here before, in row ${last.back + 1}.</b>`)} The machine has no other memory than the seed. So from here on it repeats what it did, for ever: the result is the endless list [${outs.join(', ')}, …], with ${last.back ? `row ${last.back + 1} to row ${rows.length}` : rows.length === 1 ? 'this one row' : `these ${rows.length} rows`} repeating.</p>`
          : stop ? `<p>${rows.length} steps are enough for a table. ${M.endless ?? ''} The result is an endless list. Nobody ever has all of it, and every single entry is reached after finitely many steps.</p>`
            : `<p>So far: [${outs.join(', ')}, …]. The part after the comma has not been computed. All we know about it is its seed, ${last.seed}.</p>`;
      return `<h4>A machine and its list</h4>
<p>The machine knows one thing: how to make <em>one</em> step from a seed. Press the button to let it make the next one.</p>
<div class="bar"><b>Machine</b> ${pick('load', Object.keys(L.MACHINES), name)}</div>
<p><code>${M.rule}</code></p>
<div class="bar"><b>Seed</b> ${M.seeds.map((s, i) => button(label(s), i === seed, `data-act="seed:${i}"`)).join('')}</div>
<div class="bar">${button('Next step', null, `data-act="next"${stop ? ' disabled' : ''}`)}${button('As far as possible', null, `data-act="all"${stop ? ' disabled' : ''}`)}${button('Start again', null, `data-act="again"${k === 1 ? ' disabled' : ''}`)}</div>
<div class="table"><table><tr><th></th><th>Seed</th><th>The machine answers</th></tr>${rows.map((x, i) => `<tr><td>${i + 1}</td><td><code>${x.seed}</code></td><td>${x.out === null ? '<code>nil</code>, stop' : `<code>cons <b>${x.out}</b></code> and the next seed <code>${x.next}</code>`}</td></tr>`).join('')}</table></div>
<div aria-live="polite">${text}</div>`;
    }, d => {
      const [a, v] = (d.act ?? '').split(/:(.*)/);
      if (a === 'load') load(v); else if (a === 'seed') { seed = +v; k = 1; } else if (a === 'next') k++; else if (a === 'again') k = 1;
      else if (a === 'all') { const f = L.machine(name, L.MACHINES[name].seeds[seed], MAX); k = f.rows.length; } else return false;
    });
  });

  register('x8_2-fix', root => {
    let name, g, stop = true, k = 0;
    const load = n => { name = n; g = structuredClone(L.GRAPHS[n]); k = 0; };
    load('A loop with a way out');
    const set = S => (S.length ? `{${S.map(i => LETTERS[i]).join(', ')}}` : '∅');
    const draw = (up, down) => {
      const R = 105, pos = i => [R * Math.sin(2 * Math.PI * i / g.n), -R * Math.cos(2 * Math.PI * i / g.n)];
      let s = '';
      for (const [a, b] of g.edges) {
        const [x1, y1] = pos(a), [x2, y2] = pos(b);
        if (a === b) { const u = [x1 / R, y1 / R], p = (r, t) => [x1 + r * (u[0] * Math.cos(t) - u[1] * Math.sin(t)), y1 + r * (u[0] * Math.sin(t) + u[1] * Math.cos(t))].map(v => v.toFixed(1)).join(); s += `<g class="map"><path d="M${p(17, -.7)} C${p(52, -.6)} ${p(52, .6)} ${p(20, .7)}" marker-end="url(#mh82)"/></g>`; continue; }
        const dx = x2 - x1, dy = y2 - y1, l = Math.hypot(dx, dy), bend = g.edges.some(([p, q]) => p === b && q === a) ? 16 : 0, cx = (x1 + x2) / 2 + dy / l * bend, cy = (y1 + y2) / 2 - dx / l * bend;
        const cut = (x, y, d) => { const m = Math.hypot(cx - x, cy - y); return [x + (cx - x) / m * d, y + (cy - y) / m * d].map(v => v.toFixed(1)).join(); };
        s += `<g class="map"><path d="M${cut(x1, y1, 19)} Q${cx.toFixed(1)},${cy.toFixed(1)} ${cut(x2, y2, 22)}" marker-end="url(#mh82)"/></g>`;
      }
      for (let i = 0; i < g.n; i++) { const [x, y] = pos(i), c = up.includes(i) ? 'var(--good)' : down.includes(i) ? 'var(--set)' : 'var(--line)'; s += `<g class="dot"><circle cx="${x}" cy="${y}" r="16" style="stroke:${c};stroke-width:4"/>${g.exits.includes(i) ? `<circle cx="${x}" cy="${y}" r="21" style="fill:none;stroke:var(--soft);stroke-width:1.5"/>` : ''}<text x="${x}" y="${y + 5}">${LETTERS[i]}</text></g>`; }
      return `<svg viewBox="-165 -165 330 310" style="max-width:330px;margin:auto" role="img" aria-label="Graph with arrows ${g.edges.map(([a, b]) => LETTERS[a] + ' to ' + LETTERS[b]).join(', ')}; exits ${g.exits.map(i => LETTERS[i]).join(', ') || 'none'}"><defs><marker id="mh82" viewBox="0 0 10 10" refX="8" refY="5" markerWidth="8" markerHeight="8" markerUnits="userSpaceOnUse" orient="auto"><path d="M1,1 L9,5 L1,9" fill="none" stroke="context-stroke" stroke-width="1.5"/></marker></defs>${s}</svg>`;
    };
    mount(root, () => {
      const { up, down } = L.fixpoints(g, stop), n = Math.max(up.length, down.length) - 1, at = Math.min(k, n), u = up[Math.min(at, up.length - 1)], d = down[Math.min(at, down.length - 1)];
      const least = up.at(-1), most = down.at(-1), only = most.filter(i => !least.includes(i)), none = L.range(0, g.n - 1).filter(i => !most.includes(i)), done = at === n;
      const row = (label, chain) => `<tr><th scope="row">${label}</th><td>${chain.slice(0, at + 1).map(set).join(' → ')}${at >= chain.length - 1 ? ' <span class="ok">✓ stays</span>' : ' → …'}</td></tr>`;
      const text = !done ? 'Each step applies f once more to both sets. The upper one only grows, the lower one only shrinks.'
        : `<b>Least: ${set(least)}. Greatest: ${set(most)}.</b> ${least.length === most.length ? `They are the same set, so f has only this one fixed point.${stop ? ' From no state can you walk for ever without a way to an exit.' : ''}` : `The difference is ${set(only)}: from there you can walk on for ever${stop ? ' and never reach an exit' : ''}. Going up from ∅ never finds a reason to add ${only.length > 1 ? 'them' : 'it'}. Going down from all never finds a reason to remove ${only.length > 1 ? 'them' : 'it'}.`} ${none.length ? `${set(none)} ${none.length > 1 ? 'are' : 'is'} in neither: every walk from there gets stuck${stop ? ' without an exit' : ''}.` : ''}`;
      return `<h4>From below and from above</h4>
<p>A state is a circle, and a double ring marks an exit. Choose the condition f, then apply it again and again: once starting from nothing, once starting from everything.</p>
<div class="bar"><b>Graph</b> ${pick('load', Object.keys(L.GRAPHS), name)}</div>
<div class="bar"><b>f(S)</b> ${button('exits, and states with an arrow into S', stop, 'data-act="stop:1"')}${button('states with an arrow into S', !stop, 'data-act="stop:0"')}</div>
<div class="bar">${button('Apply f', null, `data-act="next"${done ? ' disabled' : ''}`)}${button('Start again', null, `data-act="again"${k ? '' : ' disabled'}`)} <span>Applied ${at} time${at === 1 ? '' : 's'}</span></div>
<div class="cols"><div>${draw(u, d)}<p style="font-size:.85rem"><b class="ok">Green</b>: in both sets. <b style="color:var(--set)">Orange</b>: only in the lower one. Grey: in neither.</p></div>
<div><p style="font-size:.85rem">Change the graph: row → column. The last column makes a state an exit.</p><div class="table"><table class="grid-table"><tr><th></th>${L.range(0, g.n - 1).map(i => `<th scope="col">${LETTERS[i]}</th>`).join('')}<th scope="col">exit</th></tr>${L.range(0, g.n - 1).map(a => `<tr><th scope="row">${LETTERS[a]}</th>${L.range(0, g.n - 1).map(b => { const on = g.edges.some(([p, q]) => p === a && q === b); return `<td>${button(on ? '●' : '', on, `data-cell="${a},${b}" aria-label="arrow from ${LETTERS[a]} to ${LETTERS[b]}"`)}</td>`; }).join('')}<td>${button(g.exits.includes(a) ? '●' : '', g.exits.includes(a), `data-cell="${a},x" aria-label="${LETTERS[a]} is an exit"`)}</td></tr>`).join('')}</table></div></div></div>
<div class="table"><table>${row('from ∅', up)}${row('from all', down)}</table></div>
<p aria-live="polite">${text}</p>`;
    }, d => {
      if (d.cell) { const [a, b] = d.cell.split(','), i = +a; name = null; k = 0; if (b === 'x') g.exits = g.exits.includes(i) ? g.exits.filter(e => e !== i) : [...g.exits, i]; else { const j = +b, at = g.edges.findIndex(([p, q]) => p === i && q === j); at < 0 ? g.edges.push([i, j]) : g.edges.splice(at, 1); } return; }
      const [a, v] = (d.act ?? '').split(/:(.*)/);
      if (a === 'load') load(v); else if (a === 'stop') { stop = v === '1'; k = 0; } else if (a === 'next') k++; else if (a === 'again') k = 0; else return false;
    });
  });

  register('x8_2-hylo', root => {
    const INPUTS = { '3 1 4 2': [3, 1, 4, 2], '1 2 3 4': [1, 2, 3, 4], '4 2 6 1 3 5': [4, 2, 6, 1, 3, 5] };
    let sort = 'quicksort', input = '3 1 4 2', mode = 'phases', k = 0;
    const steps = () => L.events(L.grow(sort, INPUTS[input]), mode);
    mount(root, () => {
      const S = L.SORTS[sort], t = L.grow(sort, INPUTS[input]), evs = steps(), st = L.states(t, evs, k), e = evs[k - 1], here = e && L.at(t, e.path), v = x => `[${L.evaluate(S.f, x).join(', ')}]`;
      const n = L.size(t), both = [L.peak(L.events(t, 'phases')), L.peak(L.events(t))];
      const say = !e ? 'One task is waiting: the whole list.'
        : e.type === 'open' ? `The task <code>${here.src}</code> becomes <code>${here.name}</code>${here.name === 'split' || here.name === 'two' ? (here.name === 'two' && !here.src.includes(',') ? ', with two tasks. The first one is the same task again' : ', with two smaller tasks') : ', with no further task'}.`
          : here.kids.length ? `The parts are sorted. The algebra combines them to <code>${v(here)}</code>.` : `There are no parts to wait for. The algebra answers <code>${v(here)}</code> at once.`;
      const end = t.cut ? (k === evs.length ? `<p>${verdict(false, '<b>This never ends.</b>')} A list with one entry is halved into that same list and the empty one. So the task ${here.src} asks for itself, again and again. The table stops after ${n} rows, and the machine would not. The algebra is never called, however good it is.</p>` : '')
        : k === evs.length ? `<p>${verdict(true, `<b>Sorted: ${v(t)}.</b>`)} The tree has ${n} nodes. If it is built completely first, all ${both[0]} exist at the same time. If building and consuming alternate, at most ${both[1]} are open at a time. The result is the same.</p>` : '';
      return `<h4>The tree behind a sorting function</h4>
<p>First the coalgebra cuts a task into smaller ones, then the algebra puts sorted parts together.</p>
<div class="bar"><b>Method</b> ${pick('sort', Object.keys(L.SORTS), sort)}</div>
<div class="bar"><b>List</b> ${pick('input', Object.keys(INPUTS), input)}</div>
<div class="bar"><b>Order</b> ${button('first build, then consume', mode === 'phases', 'data-act="mode:phases"')}${button('both at once', mode === 'nested', 'data-act="mode:nested"')}</div>
<p>coalgebra: <code>${S.rule}</code><br>algebra: <code>${S.alg}</code></p>
${stepBar(k, evs.length)}
${outline(t, st, e?.path.join('.'), v, ['Task', 'Its layer', 'Sorted'], 'waiting')}
<div aria-live="polite"><p>${say}</p>${end}</div>`;
    }, d => {
      const [a, v] = (d.act ?? '').split(/:(.*)/);
      if (a === 'sort') { sort = v; k = 0; } else if (a === 'input') { input = v; k = 0; } else if (a === 'mode') { mode = v; k = 0; }
      else if (a === 'go') k = move(v, k, steps().length); else return false;
    });
  });
})();
