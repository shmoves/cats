// Lecture III 5.1: monads, adjunctions, operations and powers. Pure logic first, tested in test/III/5.1.test.mjs.
window.CatsLogicIII5_1 = (() => {
  const same = (x, y) => JSON.stringify(x) === JSON.stringify(y);

  /* ---- Round trips on values. none is null, some x is {some: x}, a value with a note is {v, note} ---- */
  const list = x => `[${x.join(', ')}]`;
  const MONADS = {
    list: { name: 'List', T: 'List', eta: x => [x], map: f => t => t.map(f), mu: tt => tt.flat(1), show: s => t => list(t.map(s)),
      t: [[2, 3], [7], []], tt: [[[2, 3], [], [4]], [[5]], []] },
    option: { name: 'Option', T: 'Option', eta: x => ({ some: x }), map: f => t => (t ? { some: f(t.some) } : null), mu: tt => (tt ? tt.some : null), show: s => t => (t ? `some (${s(t.some)})` : 'none').replace(/\((\d+|none)\)/, '$1'),
      t: [{ some: 2 }, null], tt: [{ some: { some: 2 } }, { some: null }, null] },
    writer: { name: 'a value with a note', T: 'Note', eta: x => ({ v: x, note: '' }), map: f => t => ({ v: f(t.v), note: t.note }), mu: tt => ({ v: tt.v.v, note: tt.note + tt.v.note }), show: s => t => `(${s(t.v)}, “${t.note}”)`,
      t: [{ v: 2, note: 'ab' }, { v: 7, note: '' }], tt: [{ v: { v: 2, note: 'b' }, note: 'a' }, { v: { v: 5, note: '' }, note: 'c' }] },
  };
  const f = n => n + 1, num = String;
  // The steps of one question on one route: [what is applied, value or object after it].
  const steps = (id, route, q, k) => {
    const m = MONADS[id], s1 = m.show(num), s2 = m.show(s1), T = m.T, em = route === 'em';
    if (q === 'object') return em
      ? [['start', 'ℕ'], ['F: the free algebra', `(${T} ℕ, μ)`], ['U: forget the evaluator', `${T} ℕ`]]
      : [['start', 'ℕ'], ['F: change nothing', 'ℕ, as an object of the Kleisli category'], ['U: apply T', `${T} ℕ`]];
    if (q === 'unit') { const x = [2, 5][k]; return [['start', num(x)], ['η of the monad', s1(m.eta(x))]]; }
    if (q === 'arrow') { const t = m.t[k]; return em
      ? [['start', s1(t)], ['U (F f) = T f', s1(m.map(f)(t))]]
      : [['start', s1(t)], ['T (η ∘ f): the program F f, inside', s2(m.map(n => m.eta(f(n)))(t))], ['μ', s1(m.mu(m.map(n => m.eta(f(n)))(t)))]]; }
    const tt = m.tt[k]; return em
      ? [['start', s2(tt)], ['U (ε at F ℕ) = the evaluator of the free algebra', s1(m.mu(tt))]]
      : [['start', s2(tt)], ['T (ε) = T (id), inside', s2(m.map(x => x)(tt))], ['μ', s1(m.mu(tt))]];
  };
  // What the given monad itself does.
  const direct = (id, q, k) => { const m = MONADS[id], s1 = m.show(num); return q === 'object' ? `${m.T} ℕ` : q === 'unit' ? s1(m.eta([2, 5][k])) : q === 'arrow' ? s1(m.map(f)(m.t[k])) : s1(m.mu(m.tt[k])); };
  const samples = (id, q) => { const m = MONADS[id], s1 = m.show(num); return q === 'object' ? [] : q === 'unit' ? ['2', '5'] : q === 'arrow' ? m.t.map(s1) : m.tt.map(m.show(s1)); };

  /* ---- Programs that return words, and homomorphisms ---- */
  const F_OUT = ['a', 'ab', 'ba', 'aa', 'b', ''], G_OUT = ['u', 'uv', 'v', 'vv', ''], WORDS = ['x', 'xy', 'yx', 'xyx', ''];
  const extend = p => w => [...w].map(c => p[c]).join('');          // from a program to a homomorphism
  const fish = (g, p) => Object.fromEntries(Object.keys(p).map(c => [c, extend(g)(p[c])]));

  /* ---- Signatures: c[i] operations with i inputs ---- */
  const sizes = c => [0, 1, 2, 3].map(n => c.reduce((s, k, i) => s + k * n ** i, 0));
  const functorName = c => { const sup = ['1', 'X', 'X²', 'X³'], out = c.flatMap((k, i) => (k ? [i === 0 ? String(k) : k === 1 ? sup[i] : `${k}·${sup[i]}`] : [])); return out.length ? out.join(' + ') : '0'; };
  const TARGETS = [
    { id: 'option', name: 'Option X', sizes: [1, 2, 3, 4], sol: [1, 1, 0, 0], why: 'One constant and one operation with one input.' },
    { id: 'monoid', name: 'operations of a monoid', sizes: [1, 2, 5, 10], sol: [1, 0, 1, 0], why: 'One constant and one operation with two inputs.' },
    { id: 'bool', name: 'Bool × X', sizes: [0, 2, 4, 6], sol: [0, 2, 0, 0], why: 'Two operations with one input, one for each boolean.' },
    { id: 'sub', name: 'subsets of X', sizes: [1, 2, 4, 8], sol: null, why: 'Size 0 says: one constant. Size 1 says: two operations in all. So there is one more, with k inputs, and at size 2 we need 1 + 2<sup>k</sup> = 4. No k does that.' },
    { id: 'unordered', name: 'unordered pairs', sizes: [0, 1, 3, 6], sol: null, why: 'Size 0 says: no constants. Size 1 says: one operation in all. With k inputs it gives 2<sup>k</sup> at size 2, and we need 3. No k does that.' },
  ];

  /* ---- Ways to multiply n factors down to one ---- */
  const L4 = ['w', 'x', 'y', 'z'], VARS = { 2: ['x', 'y'], 3: ['x', 'y', 'z'], 4: L4 };
  const wrap = t => (Array.isArray(t) ? `(${write(t)})` : t), write = t => (Array.isArray(t) ? `${wrap(t[0])}·${wrap(t[1])}` : t);
  const OPS = [
    { id: 'plus', name: 'plus', f: (a, b) => a + b, vals: { w: 7, x: 5, y: 3, z: 1 }, assoc: true },
    { id: 'max', name: 'maximum', f: Math.max, vals: { w: 7, x: 5, y: 3, z: 1 }, assoc: true },
    { id: 'join', name: 'join words', f: (a, b) => a + b, vals: { w: 'p', x: 'q', y: 'r', z: 's' }, assoc: true },
    { id: 'minus', name: 'minus', f: (a, b) => a - b, vals: { w: 7, x: 5, y: 3, z: 1 }, assoc: false },
    { id: 'mid', name: 'midpoint', f: (a, b) => (a + b) / 2, vals: { w: 8, x: 4, y: 0, z: 16 }, assoc: false },
  ];
  const step = (xs, i, f) => [...xs.slice(0, i), f(xs[i], xs[i + 1]), ...xs.slice(i + 2)];
  const pairTree = (a, b) => [a, b];
  const evalTree = (op, t) => (Array.isArray(t) ? op.f(evalTree(op, t[0]), evalTree(op, t[1])) : op.vals[t]);
  // The arrow Mⁿ → Mⁿ⁻¹ that multiplies the factors i and i+1.
  const arrowName = (n, i) => Array.from({ length: n - 1 }, (_, j) => (j === i ? 'μ' : 'id')).join(' × ');
  // One use of associativity, anywhere in the tree, in either direction.
  const moves = t => {
    if (!Array.isArray(t)) return [];
    const [l, r] = t, out = [];
    if (Array.isArray(l)) out.push([l[0], [l[1], r]]);
    if (Array.isArray(r)) out.push([[l, r[0]], r[1]]);
    return out.concat(moves(l).map(m => [m, r]), moves(r).map(m => [l, m]));
  };
  const derive = (s, t) => { // shortest chain of moves
    const seen = new Set([write(s)]); let front = [[s]];
    while (front.length) {
      const next = [];
      for (const p of front) { const e = p.at(-1); if (same(e, t)) return p; for (const m of moves(e)) if (!seen.has(write(m))) { seen.add(write(m)); next.push([...p, m]); } }
      front = next;
    }
    return null;
  };
  return { same, MONADS, steps, direct, samples, F_OUT, G_OUT, WORDS, extend, fish, sizes, functorName, TARGETS, VARS, write, OPS, step, pairTree, evalTree, arrowName, moves, derive };
})();

(() => {
  if (!window.CatsUI) return;
  const L = window.CatsLogicIII5_1, { button, mount, verdict, register } = window.CatsUI;

  register('x5_1-round', root => {
    let id = 'list', route = 'kl', q = 'arrow', k = 0;
    const Q = { object: 'an object', arrow: 'the arrow f(n) = n + 1', unit: 'the unit', mult: 'the multiplication' };
    const WHY = {
      object: { em: 'Up, the object gets the evaluator μ. Down, it loses it again.', kl: 'Here the work is done on the way down.' },
      arrow: { em: 'T f respects the evaluators, and U forgets that it does. Nothing has to be computed.', kl: 'First every result is wrapped, then the wrappers are removed. This is the law μ ∘ T η = id.' },
      unit: { em: 'The unit of the adjunction was chosen to be η.', kl: 'The unit of the adjunction was chosen to be η.' },
      mult: { em: 'The counit takes an algebra to its evaluator. The evaluator of a free algebra is μ.', kl: 'The counit is the identity, seen as a program. It does nothing, and the μ comes from U.' },
    };
    mount(root, () => {
      const st = L.steps(id, route, q, k), sm = L.samples(id, q), d = L.direct(id, q, k), end = st.at(-1)[1];
      return `<h4>Up and down again</h4>
<p>Choose a monad, one of its two adjunctions, and what to send round.</p>
<div class="bar">${Object.entries(L.MONADS).map(([i, m]) => button(m.name, i === id, `data-act="m:${i}"`)).join('')}</div>
<div class="bar">${button('through the algebras', route === 'em', 'data-act="r:em"')}${button('through the Kleisli category', route === 'kl', 'data-act="r:kl"')}</div>
<div class="bar">${Object.entries(Q).map(([i, n]) => button(n, i === q, `data-act="q:${i}"`)).join('')}</div>
${sm.length ? `<div class="bar"><span>Value:</span>${sm.map((s, i) => button(s, i === k, `data-act="k:${i}"`)).join('')}</div>` : ''}
<div aria-live="polite"><div class="table"><table><tr><th>step</th><th>result</th></tr>${st.map(([a, b], i) => `<tr><td>${a}</td><td class="${i === st.length - 1 ? 'hot' : ''}">${b}</td></tr>`).join('')}</table></div>
<ul class="checks"><li>${verdict(d === end, `The given monad itself: <b>${d}</b>. ${d === end ? 'The same.' : 'Different.'}`)}</li></ul><p>${WHY[q][route]}</p></div>`;
    }, d => { const [a, v] = d.act.split(':'); if (a === 'm') { id = v; k = 0; } else if (a === 'r') route = v; else if (a === 'q') { q = v; k = 0; } else k = +v; });
  });

  register('x5_1-compare', root => {
    let p = { x: 'ab', y: '' }, g = { a: 'uv', b: 'u' }, w = 'xyx';
    const sh = s => `[${[...s].join(', ')}]`;
    mount(root, () => {
      const c = L.fish(g, p), hf = L.extend(p)(w), left = L.extend(c)(w), right = L.extend(g)(hf), plain = Object.values(p).every(s => s.length === 1);
      const cell = (n, o, ch) => `<button data-act="${n}:${ch}" aria-label="${n} of ${ch} is ${sh(o[ch])}, change">${n}(${ch}) = ${sh(o[ch])}</button>`;
      return `<h4>Compose the programs, or the homomorphisms</h4>
<p>f takes a letter x or y and returns a list of a and b. g takes a or b and returns a list of u and v. Click to change a value.</p>
<div class="bar">${cell('f', p, 'x')}${cell('f', p, 'y')}</div><div class="bar">${cell('g', g, 'a')}${cell('g', g, 'b')}</div>
<div class="bar"><span>Start with:</span>${L.WORDS.map(s => button(sh(s), s === w, `data-act="w:${s}"`)).join('')}</div>
<div aria-live="polite"><div class="table"><table><tr><th>in the Kleisli category first</th><th>in the category of algebras</th></tr>
<tr><td>g after f, as programs:<br>x ↦ ${sh(c.x)}, &nbsp; y ↦ ${sh(c.y)}</td><td>K f on the whole list:<br>${sh(w)} ↦ ${sh(hf)}</td></tr>
<tr><td>K of this program:<br>${sh(w)} ↦ <b class="hot">${sh(left)}</b></td><td>then K g on the result:<br>${sh(hf)} ↦ <b class="hot">${sh(right)}</b></td></tr></table></div>
<ul class="checks"><li>${verdict(left === right, 'Both orders give the same list: K(g after f) = K g ∘ K f.')}</li></ul>
<p>${plain ? 'Here f returns exactly one letter each time. So f is a program without effect, and K f only renames letters.' : 'Here f does not always return exactly one letter. So K f is a homomorphism that is more than a renaming: it can change the length.'}</p></div>`;
    }, d => {
      const [a, v] = d.act.split(':');
      if (a === 'w') w = v; else { const o = a === 'f' ? p : g, all = a === 'f' ? L.F_OUT : L.G_OUT; o[v] = all[(all.indexOf(o[v]) + 1) % all.length]; }
    });
  });

  register('x5_1-pack', root => {
    let c = [1, 0, 1, 0], t = 'unordered';
    const INP = ['no input', 'one input', 'two inputs', 'three inputs'], P = ['1', 'X', 'X × X', 'X × X × X'];
    mount(root, () => {
      const s = L.sizes(c), g = L.TARGETS.find(x => x.id === t), hit = L.same(s, g.sizes), n = c.reduce((a, b) => a + b, 0);
      const miss = [0, 1, 2, 3].find(i => s[i] !== g.sizes[i]);
      return `<h4>Build a functor out of operations</h4>
<p>Set how many operations of each kind there are. The functor has one summand for each of them. Can you hit the target?</p>
<div class="table"><table><tr><th>operations with</th><th>how many</th><th>each is a function</th></tr>${c.map((k, i) => `<tr><td>${INP[i]}</td><td style="white-space:nowrap"><button data-act="c:${i}:-1" aria-label="fewer with ${INP[i]}"${k ? '' : ' disabled'}>−</button> <b>${k}</b> <button data-act="c:${i}:1" aria-label="more with ${INP[i]}"${k < 3 ? '' : ' disabled'}>+</button></td><td>${P[i]} → X</td></tr>`).join('')}</table></div>
<div class="bar"><span>Target:</span>${L.TARGETS.map(x => button(x.name, x.id === t, `data-act="t:${x.id}"`)).join('')}</div>
<div aria-live="polite"><p>F(X) = <b>${L.functorName(c)}</b></p>
<div class="table"><table class="grid-table"><tr><th>elements of X</th>${[0, 1, 2, 3].map(i => `<th>${i}</th>`).join('')}</tr><tr><td>your F(X)</td>${s.map((v, i) => `<td class="${v === g.sizes[i] ? 'hot' : 'clash'}">${v}</td>`).join('')}</tr><tr><td>${g.name}</td>${g.sizes.map(v => `<td>${v}</td>`).join('')}</tr></table></div>
<ul class="checks"><li>${hit ? verdict(true, `All four sizes agree. ${g.why}`) : verdict(false, `With ${miss} ${miss === 1 ? 'element' : 'elements'} in X you have ${s[miss]}, and the target has ${g.sizes[miss]}.`)}</li></ul>
${g.sol ? '' : `<details><summary>Is this target possible?</summary><p>No. ${g.why}</p></details>`}
<p>${n === 0 ? 'Without operations, an algebra is just a set.' : `On a set with two elements there are 2<sup>${s[2]}</sup> ways to choose ${n === 1 ? 'this operation' : `these ${n} operations`}. None of them is excluded, since a functor states no laws.`}</p></div>`;
    }, d => { const [a, i, v] = d.act.split(':'); if (a === 't') t = i; else c[+i] = Math.min(3, Math.max(0, c[+i] + +v)); });
  });

  register('x5_1-tower', root => {
    let n = 3, op = 'plus', paths = [[], []];
    mount(root, () => {
      const o = L.OPS.find(x => x.id === op), vars = L.VARS[n], v = x => (typeof x === 'string' ? `“${x}”` : String(x).replace('-', '−'));
      const run = p => { let xs = [...vars]; const rows = [xs]; for (const i of p) { xs = L.step(xs, i, L.pairTree); rows.push(xs); } return rows; };
      const sup = k => (k === 1 ? 'M' : `M${['', '', '²', '³', '⁴'][k]}`), all = paths.map(run), ends = all.map(r => r.at(-1)), done = ends.map(e => e.length === 1);
      const col = w => `<div><b>Way ${w + 1}</b><div class="table"><table>${all[w].map((xs, i) => `<tr><td style="white-space:nowrap">${i ? `${L.arrowName(xs.length + 1, paths[w][i - 1])}<br>` : ''}<b>${sup(xs.length)}</b></td><td class="${xs.length === 1 ? 'hot' : ''}">${xs.length === 1 ? L.write(xs[0]) : `(${xs.map(L.write).join(', ')})`}<br><span>${xs.length === 1 ? '' : '('}${xs.map(x => v(L.evalTree(o, x))).join(', ')}${xs.length === 1 ? '' : ')'}</span></td></tr>`).join('')}</table></div>
<div class="bar">${done[w] ? button('start again', null, `data-act="back:${w}"`) : ends[w].slice(1).map((_, i) => button(`multiply ${L.write(ends[w][i])} and ${L.write(ends[w][i + 1])}`, null, `data-act="go:${w}:${i}"`)).join('')}</div></div>`;
      let say = 'Go down to M on both sides.';
      if (done[0] && done[1]) {
        const [a, b] = ends.map(e => e[0]), x = L.evalTree(o, a), y = L.evalTree(o, b), chain = L.derive(a, b), eq = x === y;
        say = `<ul class="checks"><li>${verdict(eq, `${L.write(a)} = ${v(x)} and ${L.write(b)} = ${v(y)}.`)}</li></ul><p>${chain.length === 1 ? 'Both ways lead to the same expression. No law is needed.' : `This is an equation between two arrows ${sup(n)} → M. ${n === 3 ? 'It <b>is</b> associativity.' : `It follows from associativity in ${chain.length - 1} ${chain.length === 2 ? 'step' : 'steps'}: ${chain.map(L.write).join(' = ')}.`} ${o.assoc ? `It holds for “${o.name}”, with any values.` : eq ? `With these values “${o.name}” passes, but it is not associative.` : `“${o.name}” is not associative, so there is no reason why it should hold.`}`}</p>`;
      }
      return `<h4>Down the tower of powers</h4>
<p>Start with ${n} elements of M. Each step multiplies two neighbours and keeps the others.</p>
<div class="bar"><span>Factors:</span>${[3, 4].map(k => button(k, k === n, `data-act="n:${k}"`)).join('')}</div>
<div class="bar"><span>The operation:</span>${L.OPS.map(x => button(x.name, x.id === op, `data-act="o:${x.id}"`)).join('')}</div>
<div class="cols" style="grid-template-columns:repeat(auto-fit,minmax(14rem,1fr))">${col(0)}${col(1)}</div><div aria-live="polite">${say}</div>`;
    }, d => {
      const [a, x, y] = d.act.split(':');
      if (a === 'n') { n = +x; paths = [[], []]; } else if (a === 'o') op = x; else if (a === 'back') paths[+x] = []; else paths[+x].push(+y);
    });
  });
})();
