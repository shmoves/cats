// Lecture 7.2. CatsLogic7_2 is pure and tested in test/7.2.test.mjs; the rest draws it.
window.CatsLogic7_2 = (() => {
  /* ---------- Moving brackets ---------- */

  // A value of a nested pair type is a bit, or [left, right].
  const flip = v => (Array.isArray(v) ? v.map(flip) : 1 - v);
  const first = v => (Array.isArray(v) ? first(v[0]) : v);
  const MOVES = {
    honest: ([[x, y], z]) => [x, [y, z]],
    strange: ([[x, y], z]) => [x, [y, first(x) ? flip(z) : z]],
  };
  const BACK = {
    honest: ([x, [y, z]]) => [[x, y], z],
    strange: ([x, [y, z]]) => [[x, y], first(x) ? flip(z) : z],
  };
  // The two routes from ((a, b), c), d to a, (b, (c, d)). Each entry is the value after one move.
  const routes = (kind, [a, b, c, d]) => {
    const m = MOVES[kind], start = [[[a, b], c], d];
    const u1 = m(start), u2 = m(u1);
    const l1 = [m(start[0]), start[1]], l2 = m(l1), l3 = [l2[0], m(l2[1])];
    return { upper: [start, u1, u2], lower: [start, l1, l2, l3] };
  };
  const showPair = v => (Array.isArray(v) ? `(${v.map(showPair).join(', ')})` : String(v));
  const bits = n => Array.from({ length: 2 ** n }, (_, i) => Array.from({ length: n }, (_, k) => (i >> (n - 1 - k)) & 1));
  const meet = (kind, v) => { const r = routes(kind, v); return showPair(r.upper.at(-1)) === showPair(r.lower.at(-1)); };
  const failures = kind => bits(4).filter(v => !meet(kind, v)).length;

  /* ---------- Deriving map from the shape of a type ---------- */

  // A type with occurrences of A: 'A', a constant such as 'Nat', or [op, left, right], or ['Option', part].
  const isA = t => t === 'A', OPS = { '×': 1, '⊕': 1, '→': 1 };
  const size = t => (Array.isArray(t) ? t.slice(1).reduce((n, s) => n + size(s), 1) : 1);
  const showType = (t, a = 'A', top = true) => {
    if (!Array.isArray(t)) return isA(t) ? a : t;
    const s = t[0] === 'Option' ? `Option ${showType(t[1], a, false)}` : `${showType(t[1], a, false)} ${t[0]} ${showType(t[2], a, false)}`;
    return top ? s : `(${s})`;
  };
  const at = (t, path) => path.reduce((s, i) => s[i], t);
  const put = (t, path, v) => (path.length ? t.map((s, i) => (i === path[0] ? put(s, path.slice(1), v) : s)) : v);
  // Every occurrence of A, with the number of arrows it stands to the left of.
  const occurrences = (t, path = [], lefts = 0) => (isA(t) ? [{ path, lefts }]
    : Array.isArray(t) ? t.slice(1).flatMap((s, i) => occurrences(s, [...path, i + 1], lefts + (t[0] === '→' && i === 0 ? 1 : 0))) : []);
  const variance = t => {
    const o = occurrences(t), plus = o.some(p => p.lefts % 2 === 0), minus = o.some(p => p.lefts % 2 === 1);
    return plus && minus ? 'both' : plus ? 'co' : minus ? 'contra' : 'none';
  };
  // Lean code that turns e : t[A] into a value of t[B], or null. plus and minus name the function
  // to apply to an A that is given out, and the one to apply to a B that is asked for.
  function derive(t) {
    const v = variance(t);
    if (v === 'both') return null;
    let n = 0;
    const names = 'xyzuvwpqrs', fresh = () => names[n % 10] + (n++ >= 10 ? Math.floor((n - 1) / 10) : '');
    const go = (t, e) => {
      if (isA(t)) return `f ${e}`;
      if (!occurrences(t).length) return e;
      const [op, l, r] = t, part = (s, x) => { const c = go(s, x); return c === x ? c : `(${c})`; };
      if (op === '×') return `(${go(l, `${e}.1`)}, ${go(r, `${e}.2`)})`;
      if (op === '⊕') { const x = fresh(), y = fresh(); return `match ${e} with | .inl ${x} => .inl ${part(l, x)} | .inr ${y} => .inr ${part(r, y)}`; }
      if (op === 'Option') { const x = fresh(); return `Option.map (fun ${x} => ${go(l, x)}) ${e}`; }
      const x = fresh(), inner = part(l, x), call = `${e} ${inner}`;
      return `fun ${x} => ${go(r, occurrences(r).length ? `(${call})` : call)}`;
    };
    return { name: v === 'contra' ? 'contramap' : 'map', arg: v === 'contra' ? 'B → A' : 'A → B', body: go(t, 'e') };
  }
  const RULES = {
    'A': 'A itself: apply f',
    '×': 'a pair: treat both parts, and pair the results',
    '⊕': 'a sum: look at the tag, treat what is inside, keep the tag',
    '→': 'a function: treat the argument before calling it, and the result afterwards',
    'Option': 'another functor: use its map on what is inside',
  };
  const rulesUsed = t => {
    const used = new Set();
    const walk = s => { if (Array.isArray(s) && occurrences(s).length) { used.add(s[0]); s.slice(1).forEach(walk); } else used.add(isA(s) ? 'A' : 'const'); };
    walk(t);
    return ['const', 'A', '×', '⊕', 'Option', '→'].filter(k => used.has(k));
  };
  const LIMIT = 13;
  const PRESETS = {
    'Unit ⊕ A': ['⊕', 'Unit', 'A'],
    'Nat × A × A': ['×', 'Nat', ['×', 'A', 'A']],
    'Nat → A': ['→', 'Nat', 'A'],
    'A → Nat': ['→', 'A', 'Nat'],
    '(A → Nat) → Nat': ['→', ['→', 'A', 'Nat'], 'Nat'],
    'A → A': ['→', 'A', 'A'],
  };

  /* ---------- Moving a test along a function ---------- */

  // f: A -> B as an array. Which tests q on B satisfy q(f(a)) = p(a) for all a?
  const pushTest = (f, nB, p) => {
    const need = Array.from({ length: nB }, (_, b) => [...new Set(f.flatMap((t, a) => (t === b ? [p[a]] : [])))]);
    const clash = need.some(s => s.length > 1), free = need.filter(s => !s.length).length;
    return { need, clash, free, count: clash ? 0 : 2 ** free };
  };
  const pullTest = (f, q) => f.map(b => q[b]);

  /* ---------- The pipeline ---------- */

  const VALUES = { Word: ['cat', 'horse', ''], Nat: [0, 3, 4], Bool: [true, false] };
  const H = { name: 'length', from: 'Word', to: 'Nat', run: s => s.length };
  const PRE = {
    id: { from: 'Word', to: 'Word', run: x => x },
    stars: { from: 'Nat', to: 'Word', run: n => '*'.repeat(n) },
    spell: { from: 'Bool', to: 'Word', run: b => (b ? 'yes' : 'no') },
    isEmpty: { from: 'Word', to: 'Bool', run: s => s === '' },
  };
  const POST = {
    id: { from: 'Nat', to: 'Nat', run: x => x },
    isEven: { from: 'Nat', to: 'Bool', run: n => n % 2 === 0 },
    stars: { from: 'Nat', to: 'Word', run: n => '*'.repeat(n) },
    toNat: { from: 'Bool', to: 'Nat', run: b => (b ? 1 : 0) },
  };
  const pipeline = (f, g, x) => {
    const F = PRE[f], G = POST[g], okF = F.to === H.from, okG = G.from === H.to;
    if (!okF || !okG) return { okF, okG };
    const a = F.run(x), b = H.run(a), c = G.run(b);
    return { okF, okG, from: F.from, to: G.to, steps: [x, a, b, c], kind: f === 'id' ? (g === 'id' ? 'nothing' : 'rmap') : g === 'id' ? 'lmap' : 'dimap' };
  };

  return { MOVES, BACK, routes, showPair, bits, meet, failures, showType, size, at, put, occurrences, variance, derive, RULES, rulesUsed, LIMIT, PRESETS, OPS,
    pushTest, pullTest, VALUES, H, PRE, POST, pipeline };
})();

(() => {
  const L = window.CatsLogic7_2, { register, mount, button, verdict, drawSets } = window.CatsUI;
  const esc = s => String(s).replaceAll('&', '&amp;').replaceAll('<', '&lt;').replaceAll('>', '&gt;');
  const code = s => `<code>${esc(s)}</code>`;

  register('x7_2-pentagon', root => {
    let kind = 'honest', v = [1, 0, 1, 1];
    mount(root, () => {
      const r = L.routes(kind, v), up = L.showPair(r.upper.at(-1)), low = L.showPair(r.lower.at(-1)), ok = up === low, bad = L.failures(kind);
      const N = { P: [70, 105, '((AB)C)D'], Q: [260, 30, '(AB)(CD)'], R: [450, 105, 'A(B(CD))'], S: [145, 200, '(A(BC))D'], T: [375, 200, 'A((BC)D)'] };
      const edge = (p, q, cls) => {
        const [x1, y1] = N[p], [x2, y2] = N[q], l = Math.hypot(x2 - x1, y2 - y1), ux = (x2 - x1) / l, uy = (y2 - y1) / l, cut = k => Math.min(50 / Math.max(Math.abs(ux), .01), 19 / Math.max(Math.abs(uy), .01)) + k;
        return `<g class="map ${cls}"><path d="M${(x1 + ux * cut(0)).toFixed(1)},${(y1 + uy * cut(0)).toFixed(1)} L${(x2 - ux * cut(4)).toFixed(1)},${(y2 - uy * cut(4)).toFixed(1)}" marker-end="url(#m72)"/></g>`;
      };
      const svg = `<svg viewBox="0 0 520 235" role="img" aria-label="Five bracketings of four factors. The upper route has two moves, the lower route has three."><defs><marker id="m72" viewBox="0 0 10 10" refX="8" refY="5" markerWidth="8" markerHeight="8" markerUnits="userSpaceOnUse" orient="auto"><path d="M1,1 L9,5 L1,9" fill="none" stroke="context-stroke" stroke-width="1.5"/></marker></defs>${edge('P', 'Q', 'a')}${edge('Q', 'R', 'a')}${edge('P', 'S', 'b')}${edge('S', 'T', 'b')}${edge('T', 'R', 'b')}${Object.values(N).map(([x, y, t]) => `<text class="blob-label" x="${x}" y="${y + 5}">${t}</text>`).join('')}</svg>`;
      const row = (types, vals) => vals.map((x, i) => `<tr><td>${types[i]}</td><td${i === vals.length - 1 ? ` class="${ok ? 'hot' : 'clash'}"` : ''}>${code(L.showPair(x))}</td></tr>`).join('');
      return `<h4>Two routes to the same bracketing</h4>
<p>Four factors, each with the values 0 and 1. AB is short for A × B. Every arrow moves the brackets once. Click the values to change them, and choose what a move does.</p>
<div class="bar">${'abcd'.split('').map((n, i) => button(`${n} = ${v[i]}`, null, `data-act="bit:${i}"`)).join('')}</div>
<div class="bar">${button('Honest move', kind === 'honest', 'data-act="kind:honest"')}${button('Strange move', kind === 'strange', 'data-act="kind:strange"')}</div>
<p>${kind === 'honest' ? `${code('((x, y), z) ↦ (x, (y, z))')}. Nothing changes except the brackets.` : `${code('((x, y), z) ↦ (x, (y, z))')} if x begins with 0. If x begins with 1, every bit of z is flipped as well. This can be undone, by flipping again, so it is also an isomorphism between the right types.`}</p>
${svg}
<div class="cols" style="grid-template-columns:repeat(auto-fit,minmax(14rem,1fr))"><div class="table"><table><tr><th colspan="2">Upper route (orange)</th></tr>${row(['((AB)C)D', '(AB)(CD)', 'A(B(CD))'], r.upper)}</table></div>
<div class="table"><table><tr><th colspan="2">Lower route (blue)</th></tr>${row(['((AB)C)D', '(A(BC))D', 'A((BC)D)', 'A(B(CD))'], r.lower)}</table></div></div>
<ul class="checks" aria-live="polite"><li>${verdict(ok, ok ? 'The routes meet for this value.' : 'The routes do not meet. The two results have the same type and are different values.')}</li>
<li>${verdict(!bad, bad ? `Over all 16 values, they disagree for ${bad}. So “convert to the other bracketing” does not say which value you get.` : 'They meet for all 16 values. This is the pentagon law.')}</li></ul>`;
    }, d => {
      const [k, a] = d.act.split(':');
      if (k === 'bit') v = v.map((x, i) => (i === +a ? 1 - x : x)); else kind = a;
    });
  });

  register('x7_2-derive', root => {
    let t = L.PRESETS['Unit ⊕ A'], sel = [];
    const same = (p, q) => p.join() === q.join();
    const WRAP = { '□ × A': s => ['×', s, 'A'], 'Unit ⊕ □': s => ['⊕', 'Unit', s], 'Option □': s => ['Option', s], 'Nat → □': s => ['→', 'Nat', s], '□ → Nat': s => ['→', s, 'Nat'] };
    mount(root, () => {
      const occ = L.occurrences(t), v = L.variance(t), d = L.derive(t), part = L.at(t, sel), big = L.size(t);
      const nodes = (s, path) => {
        if (!Array.isArray(s)) {
          const o = occ.find(o => same(o.path, path)), sign = o ? (o.lefts % 2 ? '−' : '+') : '';
          return button(s + (o ? `<sup class="${o.lefts % 2 ? 'no' : 'ok'}">${sign}</sup>` : ''), same(path, sel), `data-act="sel:${path.join()}" aria-label="${s}${o ? (o.lefts % 2 ? ', minus' : ', plus') : ''}"`);
        }
        const op = button(s[0], same(path, sel), `data-act="sel:${path.join()}" aria-label="the whole part ${esc(L.showType(s))}"`);
        const inner = s[0] === 'Option' ? `${op} ${nodes(s[1], [...path, 1])}` : `${nodes(s[1], [...path, 1])} ${op} ${nodes(s[2], [...path, 2])}`;
        return path.length ? `<span>( ${inner} )</span>` : inner;
      };
      const why = {
        none: 'There is no A in this type, so F A is the same type for every A. That is a constant functor. Nothing needs to be changed, and it works in either direction.',
        co: 'Every A is marked +, so this is a functor.',
        contra: 'Every A is marked −, so this is a contravariant functor. The function has to run from B to A.',
        both: 'There is an A marked + and an A marked −. The first needs a function A → B, and the second a function B → A. Given only one of the two, the rules get stuck, in either direction.',
      }[v];
      const places = occ.map(o => `${o.lefts % 2 ? '−' : '+'} (left of ${o.lefts} arrow${o.lefts === 1 ? '' : 's'})`);
      const rules = L.rulesUsed(t).map(k => `<li>${k === 'const' ? 'a part without A: leave it alone' : `${k === 'A' ? '' : `${k} is `}${L.RULES[k]}`}</li>`).join('');
      return `<h4>A machine that derives map</h4>
<p>Build a type F A. Click a part to select it (click an operator to select everything it joins), then replace it or wrap it. The sign at each A comes from counting arrows.</p>
<div class="bar">${Object.entries(L.PRESETS).map(([n, p]) => button(n, JSON.stringify(p) === JSON.stringify(t), `data-act="load:${n}"`)).join('')}</div>
<div class="bar" style="font-size:1.05rem"><b>F A =</b> ${nodes(t, [])}</div>
<div class="bar"><span>Selected: ${code(L.showType(part))}. Replace by</span>${['A', 'Unit', 'Nat'].map(k => button(k, null, `data-act="put:${k}"`)).join('')}</div>
<div class="bar"><span>or wrap it (□ is the selection)</span>${Object.keys(WRAP).map(k => button(k, null, `data-act="wrap:${k}"${big > L.LIMIT - 2 ? ' disabled' : ''}`)).join('')}</div>
${big > L.LIMIT - 2 ? '<p>This is as large as the display allows. Replace a part to make room.</p>' : ''}
<div aria-live="polite"><p>${occ.length ? `Signs, from left to right: ${places.join(', ')}.` : ''}</p>
<p>${v === 'both' ? '<span class="no">✗</span>' : '<span class="ok">✓</span>'} ${why}</p>
${d ? `<div class="table"><pre tabindex="0"><code>${esc(`def ${d.name} (f : ${d.arg}) (e : ${L.showType(t)}) : ${L.showType(t, 'B')} :=\n  ${d.body}`)}</code></pre></div><p>Rules used:</p><ul>${rules}</ul>` : ''}</div>`;
    }, d => {
      const i = d.act.indexOf(':'), k = d.act.slice(0, i), a = d.act.slice(i + 1);
      if (k === 'load') { t = L.PRESETS[a]; sel = []; }
      else if (k === 'sel') sel = a ? a.split(',').map(Number) : [];
      else if (k === 'put') t = L.put(t, sel, a);
      else if (L.size(t) <= L.LIMIT - 2) t = L.put(t, sel, WRAP[a](L.at(t, sel)));
    });
  });

  register('x7_2-tests', root => {
    const A = ['cat', 'dog', 'lion'], B = ['3', '4', '5'];
    const presets = { 'length': [0, 0, 1], 'no collisions': [0, 1, 2], 'all to 3': [0, 0, 0] };
    let which = 'length', f = [...presets.length], p = [true, false, false], q = [false, true, true], push = true, sel = null;
    const yn = b => (b ? 'yes' : 'no');
    mount(root, () => {
      const r = L.pushTest(f, 3, p), back = L.pullTest(f, q);
      const clashed = r.need.flatMap((s, b) => (s.length > 1 ? [b] : []));
      const arrows = f.map((t, i) => ({ from: [0, i], to: [1, t], cls: push && clashed.includes(t) ? 'bad' : 'a' }));
      const left = A.map((a, i) => `<tr><td>${a}</td><td>${push ? button(yn(p[i]), null, `data-act="p:${i}" aria-label="test on ${a}: ${yn(p[i])}"`) : yn(back[i])}</td></tr>`).join('');
      const right = B.map((b, j) => {
        if (!push) return `<tr><td>${b}</td><td>${button(yn(q[j]), null, `data-act="q:${j}" aria-label="test on ${b}: ${yn(q[j])}"`)}</td></tr>`;
        const s = r.need[j];
        return `<tr><td>${b}</td><td class="${s.length > 1 ? 'clash' : ''}">${s.length > 1 ? 'yes and no at once' : s.length ? `must be ${yn(s[0])}` : 'nobody says'}</td></tr>`;
      }).join('');
      const say = !push ? 'It always works, and there is exactly one answer. To test a word, send it along f and test the number. Nothing about f matters except that it is a function.'
        : r.clash ? `No test on B agrees with the test on A. ${clashed.map(b => `At ${B[b]}, f sends words with different answers to the same number.`).join(' ')}`
        : r.free ? `${r.count} tests on B agree with the test on A. At ${B.filter((_, b) => !r.need[b].length).join(' and ')} the answer is a free guess, because f sends no word there.${new Set(f).size < 3 && r.free ? ' And it works only by luck: change one answer on A, and the words that share a number may disagree.' : ''}`
        : 'There is exactly one, because this f happens to be an isomorphism. The answers travel along the inverse of f, which most functions do not have.';
      return `<h4>Can a test travel along f?</h4>
<p>f goes from the words A to the numbers B. A <em>test</em> gives yes or no for each element. At the start, the test on A is “begins with c” and the one on B is “more than 3”. To change f, click a word and then its new target.</p>
<div class="bar">${Object.keys(presets).map(n => button(n, n === which, `data-act="load:${n}"`)).join('')}</div>
<div class="bar">${button('Given a test on A, find one on B', push, 'data-act="dir:push"')}${button('Given a test on B, find one on A', !push, 'data-act="dir:pull"')}</div>
<div class="cols"><div>${drawSets([{ name: 'A', items: A }, { name: 'B', items: B }], arrows, () => true, sel)}</div>
<div><div class="table"><table><tr><th>on A</th><th>${push ? 'given (click)' : 'result'}</th></tr>${left}</table></div><div class="table"><table><tr><th>on B</th><th>${push ? 'wanted' : 'given (click)'}</th></tr>${right}</table></div></div></div>
<p aria-live="polite">${verdict(!push || !r.clash, say)}</p>`;
    }, d => {
      if (d.dot) {
        const [c, i] = d.dot.split(',').map(Number);
        if (c === 0) sel = sel?.[1] === i ? null : [0, i];
        else if (sel) { f[sel[1]] = i; which = null; } else return false;
        return;
      }
      const [k, a] = d.act.split(':');
      if (k === 'load') { which = a; f = [...presets[a]]; sel = null; }
      else if (k === 'dir') push = a === 'push';
      else if (k === 'p') p[+a] = !p[+a]; else q[+a] = !q[+a];
    });
  });

  register('x7_2-dimap', root => {
    let f = 'stars', g = 'isEven', x = 1;
    const show = v => (typeof v === 'string' ? `"${v}"` : String(v));
    const type = (n, o) => `${n} : ${o.from} → ${o.to}`;
    mount(root, () => {
      const F = L.PRE[f], G = L.POST[g], inputs = L.VALUES[F.from], r = L.pipeline(f, g, inputs[x % inputs.length]);
      const text = {
        nothing: 'Both functions are identities, so nothing changes: dimap id id = id. This is the identity law.',
        lmap: 'Only the argument is adapted. This special case is lmap, the contravariant half. It is h ∘ f.',
        rmap: 'Only the result is adapted. This special case is rmap, the covariant half. It is the fmap of Reader, g ∘ h.',
        dimap: 'Both ends are adapted. You get the same function if you adapt the argument first and the result later, or the other way round.',
      };
      const out = !r.okF || !r.okG ? `<p class="no">✗ The pieces do not fit.</p>
${r.okF ? '' : `<p>${code(type(f, F))} starts at Word. But h must be <em>given</em> a Word, so the function in front of h must <em>end</em> at Word. It has to run from the new argument type to the old one.</p>`}
${r.okG ? '' : `<p>${code(type(g, G))} ends at Nat. But h <em>gives</em> a Nat, so the function behind h must <em>start</em> at Nat. It has to run from the old result type to the new one.</p>`}`
        : `<p><span class="ok">✓</span> The result has type ${code(`${r.from} → ${r.to}`)}. Give it an input:</p>
<div class="bar">${inputs.map((v, i) => button(esc(show(v)), i === x % inputs.length, `data-act="x:${i}"`)).join('')}</div>
<div class="table"><table><tr><th>input, ${r.from}</th><th>after f, Word</th><th>after h, Nat</th><th>after g, ${r.to}</th></tr><tr>${r.steps.map(s => `<td>${code(show(s))}</td>`).join('')}</tr></table></div>
<p>${text[r.kind]}</p>`;
      return `<h4>Adapt both ends</h4>
<p>In the middle is h = ${code(type('length', L.H))}. Choose a function for the front and one for the back.</p>
<div class="bar"><span>Front, f:</span>${Object.entries(L.PRE).map(([k, o]) => button(type(k, o), k === f, `data-act="f:${k}"`)).join('')}</div>
<div class="bar"><span>Back, g:</span>${Object.entries(L.POST).map(([k, o]) => button(type(k, o), k === g, `data-act="g:${k}"`)).join('')}</div>
<p>${code('dimap f g h = g ∘ h ∘ f')}</p><div aria-live="polite">${out}</div>`;
    }, d => {
      const [k, a] = d.act.split(':');
      if (k === 'f') f = a; else if (k === 'g') g = a; else x = +a;
    });
  });
})();
