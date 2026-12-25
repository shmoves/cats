// Lecture 8.2. CatsLogic8_2 is pure and tested in test/8.2.test.mjs; the rest draws it.
window.CatsLogic8_2 = (() => {
  /* ---- Laws of exponents: one table of choices, read in two ways ---- */
  const sub = n => String(n).replace(/\d/g, d => '₀₁₂₃₄₅₆₇₈₉'[d]);
  const names = (x, n) => Array.from({ length: n }, (_, i) => x + sub(i + 1));
  const LAWS = {
    case: { law: ['A^(B + C)', 'A^B × A^C'], types: ['B + C → A', '(B → A) × (C → A)'] },
    curry: { law: ['(A^B)^C', 'A^(B × C)'], types: ['C → (B → A)', 'B × C → A'] },
    pair: { law: ['(A × B)^C', 'A^C × B^C'], types: ['C → A × B', '(C → A) × (C → B)'] },
  };
  // One cell for each independent choice; `values` lists what may be chosen there.
  const cells = (law, s) => {
    const a = names('a', s.A), b = names('b', s.B), c = names('c', s.C);
    if (law === 'case') return [...b.map(x => ({ at: x, side: 0, values: a })), ...c.map(x => ({ at: x, side: 1, values: a }))];
    if (law === 'curry') return c.flatMap(y => b.map(x => ({ at: `${x}, ${y}`, b: x, c: y, values: a })));
    return c.flatMap(y => [{ at: `${y}, first`, c: y, side: 0, values: a }, { at: `${y}, second`, c: y, side: 1, values: b }]);
  };
  const total = (law, s) => cells(law, s).reduce((n, c) => n * c.values.length, 1);
  // choice[i] is an index into the values of cell i. Both sides as lists of "input ↦ output" lines.
  const readings = (law, s, choice) => {
    const cs = cells(law, s).map((c, i) => ({ ...c, v: c.values[choice[i]] }));
    const fn = xs => `{${xs.map(x => `${x.b} ↦ ${x.v}`).join(', ')}}`;
    if (law === 'case') return {
      left: [{ name: 'h', lines: cs.map(c => `${c.side ? 'inr' : 'inl'} ${c.at} ↦ ${c.v}`) }],
      right: [0, 1].map(k => ({ name: 'fg'[k], lines: cs.filter(c => c.side === k).map(c => `${c.at} ↦ ${c.v}`) })) };
    const byC = names('c', s.C).map(y => [y, cs.filter(c => c.c === y)]);
    if (law === 'curry') return {
      left: [{ name: 'h', lines: byC.map(([y, xs]) => `${y} ↦ ${fn(xs)}`) }],
      right: [{ name: 'k', lines: cs.map(c => `(${c.b}, ${c.c}) ↦ ${c.v}`) }] };
    return {
      left: [{ name: 'h', lines: byC.map(([y, xs]) => `${y} ↦ (${xs[0].v}, ${xs[1].v})`) }],
      right: [0, 1].map(k => ({ name: 'fg'[k], lines: byC.map(([y, xs]) => `${y} ↦ ${xs[k].v}`) })) };
  };
  const formula = (law, { A, B, C }) => ({
    case: [`${A}^(${B} + ${C})`, `${A}^${B} × ${A}^${C}`], curry: [`(${A}^${B})^${C}`, `${A}^(${B} × ${C})`], pair: [`(${A} × ${B})^${C}`, `${A}^${C} × ${B}^${C}`],
  })[law];

  /* ---- Formulas. {k:'atom',v} | {k:'T'} | {k:'F'} | {k:'and'|'or'|'imp',l,r} ---- */
  const T = { k: 'T' }, F = { k: 'F' };
  function parse(src) {
    const toks = src.match(/[A-Z]|[()&|~>]/g) ?? [];
    let i = 0;
    const imp = () => { const l = or(); if (toks[i] === '>') { i++; return { k: 'imp', l, r: imp() }; } return l; };
    const or = () => { const l = and(); if (toks[i] === '|') { i++; return { k: 'or', l, r: or() }; } return l; };
    const and = () => { const l = un(); if (toks[i] === '&') { i++; return { k: 'and', l, r: and() }; } return l; };
    const un = () => {
      const t = toks[i++];
      if (t === '~') return { k: 'imp', l: un(), r: F };
      if (t === '(') { const e = imp(); if (toks[i++] !== ')') throw new Error('bracket'); return e; }
      if (t === 'T') return T;
      if (t === 'F') return F;
      if (/^[A-Z]$/.test(t ?? '')) return { k: 'atom', v: t };
      throw new Error(`unexpected ${t}`);
    };
    const e = imp();
    if (i < toks.length) throw new Error('rest');
    return e;
  }
  const key = e => (e.k === 'atom' ? e.v : e.l ? `(${key(e.l)}${{ and: '&', or: '|', imp: '>' }[e.k]}${key(e.r)})` : e.k);
  const same = (p, q) => key(p) === key(q);
  const VIEWS = {
    logic: { and: '∧', or: '∨', imp: '→', T: 'True', F: 'False', not: true },
    types: { and: '×', or: '⊕', imp: '→', T: 'Unit', F: 'Empty' },
    arrows: { and: '×', or: '+', imp: '⇒', T: '1', F: '0' },
  };
  const prec = { imp: 1, or: 2, and: 3 };
  const show = (e, view = 'logic', ctx = 0) => {
    const v = VIEWS[view];
    if (e.k === 'atom') return e.v;
    if (!e.l) return v[e.k];
    if (v.not && e.k === 'imp' && e.r.k === 'F') return '¬ ' + show(e.l, view, 4);
    const p = prec[e.k], s = `${show(e.l, view, p + 1)} ${v[e.k]} ${show(e.r, view, p)}`;
    return p < ctx ? `(${s})` : s;
  };

  /* ---- Two verdicts: the truth table, and a decision procedure for programs ---- */
  const atoms = (e, out = new Set()) => { if (e.k === 'atom') out.add(e.v); else if (e.l) { atoms(e.l, out); atoms(e.r, out); } return out; };
  const value = (e, env) => ({ atom: () => env[e.v], T: () => true, F: () => false, and: () => value(e.l, env) && value(e.r, env), or: () => value(e.l, env) || value(e.r, env), imp: () => !value(e.l, env) || value(e.r, env) })[e.k]();
  // null if true in every row, otherwise a row in which it is false.
  const counterRow = e => {
    const vs = [...atoms(e)].sort();
    for (let m = 0; m < 2 ** vs.length; m++) { const env = Object.fromEntries(vs.map((v, i) => [v, !!(m >> i & 1)])); if (!value(e, env)) return env; }
    return null;
  };
  // Is there a program of type `goal` from inputs of types `ctx`, uniformly in all atoms?
  // Dyckhoff's terminating calculus for intuitionistic propositional logic.
  const imp = (l, r) => ({ k: 'imp', l, r });
  const provable = (ctx, goal) => {
    const memo = new Map();
    const go = (ctx, g) => {
      const m = new Map(ctx.map(h => [key(h), h]));
      const k = [...m.keys()].sort().join(',') + '⊢' + key(g);
      if (memo.has(k)) return memo.get(k);
      const r = step([...m.values()], g);
      memo.set(k, r);
      return r;
    };
    const step = (hs, g) => {
      if (g.k === 'T' || hs.some(h => h.k === 'F' || same(h, g))) return true;
      if (g.k === 'and') return go(hs, g.l) && go(hs, g.r);
      if (g.k === 'imp') return go([...hs, g.l], g.r);
      for (const h of hs) {
        const rest = hs.filter(x => x !== h);
        if (h.k === 'T') return go(rest, g);
        if (h.k === 'and') return go([...rest, h.l, h.r], g);
        if (h.k === 'or') return go([...rest, h.l], g) && go([...rest, h.r], g);
        if (h.k !== 'imp') continue;
        const { l, r } = h;
        if (l.k === 'T' || (l.k === 'atom' && rest.some(x => same(x, l)))) return go([...rest, r], g);
        if (l.k === 'F') return go(rest, g);
        if (l.k === 'and') return go([...rest, imp(l.l, imp(l.r, r))], g);
        if (l.k === 'or') return go([...rest, imp(l.l, r), imp(l.r, r)], g);
      }
      if (g.k === 'or' && (go(hs, g.l) || go(hs, g.r))) return true;
      return hs.some(h => {
        if (h.k !== 'imp' || h.l.k !== 'imp') return false;
        const rest = hs.filter(x => x !== h);
        return go([...rest, imp(h.l.r, h.r)], h.l) && go([...rest, h.r], g);
      });
    };
    return go(ctx, goal);
  };

  /* ---- Building a program step by step. A term is a tree whose gaps are {t:'hole'} ---- */
  const hkey = (ctx, goal) => [...new Set(ctx.map(h => key(h.type)))].sort().join(',') + '⊢' + key(goal);
  const hole = (ctx, goal, seen = []) => ({ t: 'hole', ctx, goal, seen: [...seen, hkey(ctx, goal)] });
  const start = goal => hole([], goal);
  const fresh = (ctx, type) => {
    const base = type.k === 'atom' ? type.v.toLowerCase() : type.k === 'F' ? 'c' : type.k === 'imp' && type.r.k === 'F' ? 'n' + (type.l.k === 'atom' ? type.l.v.toLowerCase() : '') : 'h';
    const used = new Set(ctx.map(h => h.name));
    if (!used.has(base) && base !== 'n') return base;
    for (let i = 1; ; i++) if (!used.has(base + sub(i))) return base + sub(i);
  };
  const add = (ctx, ...types) => { const out = [...ctx], names = []; for (const type of types) { const name = fresh(out, type); names.push(name); out.push({ name, type }); } return [out, names]; };
  const holes = t => (t.t === 'hole' ? [t] : (t.kids ?? []).flatMap(holes));
  // Every sensible next step at a gap. A step that only leads back to an earlier situation is left out.
  function moves(h) {
    const { ctx, goal, seen } = h, out = [], has = t => ctx.some(x => same(x.type, t)), sub_ = (c, g) => hole(c, g, seen);
    const push = (id, kind, info, term) => { if (!(term.kids ?? []).some(k => seen.includes(hkey(k.ctx, k.goal)))) out.push({ id, kind, ...info, term }); };
    for (const x of ctx) if (same(x.type, goal)) push(`use:${x.name}`, 'use', { h: x }, { t: 'var', name: x.name });
    if (goal.k === 'T') push('triv', 'triv', {}, { t: 'triv' });
    if (goal.k === 'imp') { const [c, [n]] = add(ctx, goal.l); push('intro', 'intro', { type: goal.l }, { t: 'lam', name: n, kids: [sub_(c, goal.r)] }); }
    if (goal.k === 'and') push('pair', 'pair', { l: goal.l, r: goal.r }, { t: 'pair', kids: [sub_(ctx, goal.l), sub_(ctx, goal.r)] });
    if (goal.k === 'or') { push('inl', 'inl', { type: goal.l }, { t: 'inl', kids: [sub_(ctx, goal.l)] }); push('inr', 'inr', { type: goal.r }, { t: 'inr', kids: [sub_(ctx, goal.r)] }); }
    for (const x of ctx) {
      const { type: y, name } = x;
      if (y.k === 'F') push(`absurd:${name}`, 'absurd', { h: x }, { t: 'absurd', name });
      if (y.k === 'and' && !(has(y.l) && has(y.r))) { const [c, ns] = add(ctx, y.l, y.r); push(`open:${name}`, 'open', { h: x }, { t: 'open', name, ns, kids: [sub_(c, goal)] }); }
      if (y.k === 'or' && !has(y.l) && !has(y.r)) {
        const [c, [n]] = add(ctx, y.l), [d, [m]] = add(ctx, y.r);
        push(`cases:${name}`, 'cases', { h: x }, { t: 'cases', name, ns: [n, m], kids: [sub_(c, goal), sub_(d, goal)] });
      }
      if (y.k === 'imp' && !has(y.r)) {
        if (same(y.r, goal)) push(`apply:${name}`, 'apply', { h: x, type: y.l }, { t: 'app', name, kids: [sub_(ctx, y.l)] });
        else { const [c, [n]] = add(ctx, y.r); push(`apply:${name}`, 'apply', { h: x, type: y.l }, { t: 'have', name, n, kids: [sub_(ctx, y.l), sub_(c, goal)] }); }
      }
    }
    return out;
  }
  // Can this gap be filled from here with the steps on offer?
  const canFinish = h => fillable(h) && moves(h).some(m => (m.term.kids ?? []).every(canFinish));
  const fillable = h => provable(h.ctx.map(x => x.type), h.goal);
  // Replace the first gap.
  function fill(t, term) {
    if (t.t === 'hole') return term;
    const i = (t.kids ?? []).findIndex(k => holes(k).length);
    return { ...t, kids: t.kids.map((k, j) => (j === i ? fill(k, term) : k)) };
  }
  // Lean source. Gaps are printed as ?1, ?2, …
  function print(term) {
    let n = 0;
    const pad = d => '\n' + '  '.repeat(d);
    const simple = new Set(['hole', 'var', 'triv', 'pair']);
    const arg = (t, d) => (simple.has(t.t) ? go(t, d) : `(${go(t, d)})`);
    const go = (t, d) => {
      const k = t.kids;
      switch (t.t) {
        case 'hole': return `?${++n}`;
        case 'var': return t.name;
        case 'triv': return 'trivial';
        case 'lam': return `fun ${t.name} => ${go(k[0], d)}`;
        case 'pair': return `⟨${part(k[0], d)}, ${part(k[1], d)}⟩`;
        case 'inl': case 'inr': return `.${t.t} ${arg(k[0], d)}`;
        case 'absurd': return `nomatch ${t.name}`;
        case 'app': return `${t.name} ${arg(k[0], d)}`;
        case 'open': return `match ${t.name} with${pad(d + 1)}| ⟨${t.ns.join(', ')}⟩ => ${go(k[0], d + 1)}`;
        case 'cases': return `match ${t.name} with${pad(d + 1)}| .inl ${t.ns[0]} => ${arg2(k[0], d + 1)}${pad(d + 1)}| .inr ${t.ns[1]} => ${go(k[1], d + 1)}`;
        default: return `have ${t.n} := ${t.name} ${arg(k[0], d + 1)}${pad(d + 1)}${go(k[1], d + 1)}`;
      }
    };
    // A match inside the first case needs brackets, or its cases would swallow the second one.
    const hasMatch = t => t.t === 'cases' || t.t === 'open' || (t.kids ?? []).some(hasMatch);
    const arg2 = (t, d) => (hasMatch(t) ? `(${go(t, d)})` : go(t, d));
    // `nomatch c, x` would be read as one `nomatch` of two things.
    const tricky = t => ['cases', 'open', 'absurd', 'have'].includes(t.t) || (t.kids ?? []).some(tricky);
    const part = (t, d) => (t.t !== 'pair' && tricky(t) ? `(${go(t, d)})` : go(t, d));
    return go(term, 0);
  }

  const TASKS = [
    ['“And” can be swapped', 'P & Q > Q & P'], ['“Or” can be swapped', 'P | Q > Q | P'], ['Modus ponens', '(P > Q) & P > Q'],
    ['Implications form a chain', '(P > Q) & (Q > R) > (P > R)'], ['Law 1: cases', '(P | Q > R) > (P > R) & (Q > R)'], ['Law 2: currying', '(P & Q > R) > (P > (Q > R))'],
    ['Adding two “not”s', 'P > ~~P'], ['Removing two “not”s', '~~P > P'], ['Excluded middle', 'P | ~P'], ['Not refutable', '~~(P | ~P)'], ['The missing De Morgan law', '~(P & Q) > ~P | ~Q'],
  ];
  const SORT = [
    ['P > P | Q', 'Return the input with the tag inl.'],
    ['P | Q > P', 'If only Q is true, the left side is true and P is false. As a program: given inr q, you have no P.'],
    ['~~P > P', 'The truth table is fine in both rows. But a value of ¬¬P is a function that accepts refutations of P. No P can be taken out of it.'],
    ['~~~P > ~P', 'Surprisingly, this one works: given a p, build ¬¬P from it and hand that to the input. Two “not”s can be removed if a third one stands in front of the statement.'],
    ['(P > Q) > (~Q > ~P)', 'The contrapositive: compose with the function into False. This direction needs no axiom.'],
    ['(~Q > ~P) > (P > Q)', 'The way back gives only P → ¬¬Q, and then you would have to remove two “not”s.'],
    ['(P > Q) > (Q > P)', 'The converse. With P false and Q true, the left side is true and the right side is false.'],
    ['~(P | Q) > ~P & ~Q', 'The first law of exponents with base False. From a function on the sum you get two functions.'],
    ['~(P & Q) > ~P | ~Q', 'You would have to say which of the two is false. Knowing that they are not both true does not tell you.'],
    ['~P | Q > (P > Q)', 'By cases. If you have ¬P, then an input p gives a contradiction, and anything follows. If you have a q, return it.'],
    ['(P > Q) > ~P | Q', 'From a function you cannot find out whether its input type has an element. The truth table does not mind.'],
    ['(P > (Q > R)) > (P & Q > R)', 'Uncurrying, the second law of exponents.'],
  ].map(([src, why]) => ({ src, why }));
  const verdictOf = e => (provable([], e) ? 'program' : counterRow(e) ? 'false' : 'classical');

  return { LAWS, cells, total, readings, formula, parse, key, show, value, counterRow, provable, start, holes, moves, canFinish, fillable, fill, print, TASKS, SORT, verdictOf, sub };
})();

(() => {
  const L = window.CatsLogic8_2, { button, mount, register, verdict } = window.CatsUI;
  const esc = s => String(s).replace(/[&<>"]/g, c => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;' }[c]));
  const code = s => `<code>${esc(s)}</code>`;
  const pow = s => esc(s).replace(/\^\(([^)]*)\)|\^(\w+)/g, (_, a, b) => `<sup>${a ?? b}</sup>`);

  register('x8_2-laws', root => {
    let law = 'case', choice = [];
    const s = { A: 2, B: 2, C: 1 };
    const label = { case: 'Sum in the exponent', curry: 'Power of a power', pair: 'Power of a product' };
    const fix = () => { choice = L.cells(law, s).map((c, i) => Math.min(choice[i] ?? 0, Math.max(0, c.values.length - 1))); };
    fix();
    mount(root, () => {
      const cs = L.cells(law, s), n = L.total(law, s), info = L.LAWS[law], fm = L.formula(law, s);
      const stepper = v => `<span style="white-space:nowrap">|${v}| = <b>${s[v]}</b> <button data-act="dec:${v}" aria-label="make ${v} smaller"${s[v] <= 0 ? ' disabled' : ''}>−</button> <button data-act="inc:${v}" aria-label="make ${v} bigger"${s[v] >= 3 ? ' disabled' : ''}>+</button></span>`;
      const block = (title, parts) => `<div><b>${pow(title)}</b>${parts.map(p => `<div style="margin-top:.4rem">${p.name} : ${p.lines.length ? p.lines.map(l => `<br>${code(l)}`).join('') : '<em>no inputs, so nothing to fill in</em>'}</div>`).join('')}</div>`;
      const bg = c => (c.side === 1 ? 'var(--cat-bg)' : c.side === 0 ? 'var(--set-bg)' : 'transparent');
      const missing = cs.find(c => !c.values.length);
      const body = missing ? `<p>There is an input (${esc(missing.at)}) that needs an answer, and the type of answers is empty. So there are no functions, on either side.</p>`
        : `<p>${cs.length ? 'These are all the choices you have. Click one to change it.' : 'There are no choices to make.'}</p><div class="bar">${cs.map((c, i) => `<span style="white-space:nowrap;background:${bg(c)};padding:.2rem .4rem;border-radius:6px">${esc(c.at)}: ${button(c.values[choice[i]], null, `data-cell="${i}" aria-label="${esc(c.at)}: ${c.values[choice[i]]}. Change"`)}</span>`).join('')}</div>`;
      const r = missing ? null : L.readings(law, s, choice);
      const note = missing ? '' : !cs.length ? (law === 'curry' && s.C ? 'There are no pairs, so the right side is the empty function. The left side still has inputs: it sends every c to the empty function. One function on each side.' : 'One function on each side: the empty one, or a pair of empty ones.')
        : { case: 'Left: one function that looks at the tag. Right: two functions, one for each tag. The colours show which half of the choices belongs to which function.',
          curry: 'Left: each c gives a whole function. Right: each pair gives one answer. The same answers, cut into rows or not.',
          pair: 'Left: each input gives a pair. Right: the first parts and the second parts are collected separately.' }[law];
      return `<h4>One set of choices, two readings</h4>
<p>Pick a law and make a function. Both sides of the law show the function you made.</p>
<div class="bar">${Object.keys(label).map(k => button(label[k], k === law, `data-act="law:${k}"`)).join('')}</div>
<div class="bar">${['A', 'B', 'C'].map(stepper).join(' &nbsp; ')}</div>
${body}
<div aria-live="polite">${r ? `<div class="cols" style="grid-template-columns:repeat(auto-fit,minmax(min(100%,13rem),1fr))">${block(`${info.law[0]}, that is ${info.types[0]}`, r.left)}${block(`${info.law[1]}, that is ${info.types[1]}`, r.right)}</div><p>${note}</p>` : ''}
<p>How many: ${pow(fm[0])} = ${pow(fm[1])} = <b>${n}</b>.${(law === 'pair' ? !s.C && !(s.A && s.B) : !s.A && !(s.B && s.C)) ? ' (For counting functions, 0<sup>0</sup> = 1: there is one function from the empty type to itself.)' : ''}</p></div>`;
    }, d => {
      if (d.cell) { const i = +d.cell; choice[i] = (choice[i] + 1) % L.cells(law, s)[i].values.length; return; }
      const [k, v] = d.act.split(':');
      if (k === 'law') { law = v; choice = []; } else s[v] += k === 'inc' ? 1 : -1;
      fix();
    });
  });

  register('x8_2-prove', root => {
    const names = { logic: 'Statements', types: 'Types', arrows: 'Arrows' };
    let task = 0, view = 'logic', history = [L.start(L.parse(L.TASKS[0][1]))], check = false;
    const label = (m, v) => {
      const f = e => code(L.show(e, v)), h = m.h && code(m.h.name), w = { logic: 0, types: 1, arrows: 2 }[v];
      return {
        use: () => [`Use ${h}: it is what we want`, `Return ${h}`, `Project to ${h}`],
        triv: () => ['True needs no argument', 'Return the only value', 'Take the only arrow to 1'],
        intro: () => [`Assume ${f(m.type)}`, `Take an input of type ${f(m.type)}`, `Curry: move ${f(m.type)} to the source`],
        pair: () => ['Prove both parts', 'Build a pair', 'Pair two arrows'],
        inl: () => [`Prove the left side, ${f(m.type)}`, `Return <code>inl</code> of a ${f(m.type)}`, `Go through the left injection, from ${f(m.type)}`],
        inr: () => [`Prove the right side, ${f(m.type)}`, `Return <code>inr</code> of a ${f(m.type)}`, `Go through the right injection, from ${f(m.type)}`],
        absurd: () => [`${h} is a contradiction: finished`, `${h} is in Empty: no case to write`, `Take the only arrow out of 0`],
        open: () => [`Split ${h} into its two parts`, `Take the pair ${h} apart`, `Use both projections of ${h}`],
        cases: () => [`Go through both cases of ${h}`, `Look at the tag of ${h}`, `One arrow for each half of ${h}`],
        apply: () => [`Use ${h}, after proving ${f(m.type)}`, `Call ${h} with a ${f(m.type)}`, `Evaluate ${h} at a ${f(m.type)}`],
      }[m.kind]()[w];
    };
    const draw = mount(root, () => {
      const goal = L.parse(L.TASKS[task][1]), term = history.at(-1), gaps = L.holes(term), h = gaps[0], fine = L.verdictOf(goal);
      const row = L.counterRow(goal);
      let main;
      if (!h) main = `<p>${verdict(true, `Finished in ${history.length - 1} steps. The program above is a proof of ${code(L.show(goal))}, a function of type ${code(L.show(goal, 'types'))} for all types, and a description of an arrow that exists in every category with these constructions.`)}</p>`;
      else {
        const ms = L.moves(h), ctx = h.ctx;
        const src = view === 'arrows' ? `Wanted: an arrow ${code(`${ctx.length ? ctx.map(x => L.show(x.type, 'arrows', 4)).join(' × ') : '1'} ⟶ ${L.show(h.goal, 'arrows')}`)}.${ctx.length ? ` ${ctx.length > 1 ? 'The factors of the source are' : 'The source is'} called ${ctx.map(x => code(x.name)).join(', ')}.` : ''}`
          : view === 'types' ? `Wanted: a value of type ${code(L.show(h.goal, 'types'))}. ${ctx.length ? `Available: ${ctx.map(x => code(`${x.name} : ${L.show(x.type, 'types')}`)).join(' ')}` : 'Nothing is available yet.'}`
          : `To prove: ${code(L.show(h.goal))}. ${ctx.length ? `You may use: ${ctx.map(x => code(`${x.name} : ${L.show(x.type)}`)).join(' ')}` : 'You have no assumptions yet.'}`;
        const ok = L.canFinish(h), rest = gaps.slice(1).every(L.canFinish);
        const whole = fine === 'program' ? 'But the whole task can be solved. Undo, and choose differently.'
          : `And no other choice helps: no program has this type for all P${/Q/.test(L.TASKS[task][1]) ? ' and Q' : ''}. ${row ? 'It is not even true in classical logic.' : 'Yet the truth table says “true” in every row. This is one of the principles that classical logic has and programs do not.'}`;
        const status = !ms.length ? `<p>${verdict(false, `Stuck. ${L.fillable(h) ? 'Every step from here would lead back to a situation you have already been in.' : 'Nothing you have fits this gap.'} ${whole}`)}</p>`
          : check ? `<p>${ok && rest ? verdict(true, 'Every gap can still be filled.') : verdict(false, `Dead end: ${ok ? 'a later gap' : 'this gap'} cannot be filled any more, although there are moves left. ${whole}`)}</p>` : '';
        main = `<p>${gaps.length > 1 ? `<b>Gap 1 of ${gaps.length}.</b> ` : ''}${src}</p><div class="bar">${ms.map(m => button(label(m, view), null, `data-act="move:${m.id}"`)).join('')}</div>${status}`;
      }
      return `<h4>Build a proof</h4>
<p>Each step fills a gap in a Lean program. Gaps are written ?1, ?2 and so on. Switch the language at any time: the steps stay the same.</p>
<div class="bar"><label style="min-width:0;max-width:100%">Task: <select style="max-width:100%">${L.TASKS.map(([n, f], i) => `<option value="${i}"${i === task ? ' selected' : ''}>${esc(n)}: ${esc(L.show(L.parse(f)))}</option>`).join('')}</select></label></div>
<div class="bar" role="group" aria-label="Language">${Object.keys(names).map(v => button(names[v], v === view, `data-act="view:${v}"`)).join('')}</div>
<p>The whole task: ${code(L.show(goal, view))}</p>
<pre tabindex="0"><code>${esc(L.print(term))}</code></pre>
<div aria-live="polite">${main}</div>
<div class="bar">${button('Undo', null, `data-act="undo"${history.length < 2 ? ' disabled' : ''}`)}${button('Start again', null, `data-act="reset"${history.length < 2 ? ' disabled' : ''}`)}${h ? button('Am I on track?', check, 'data-act="check"') : ''}</div>`;
    }, d => {
      const [k, ...v] = d.act.split(':');
      if (k === 'view') view = v[0];
      else if (k === 'undo') { history.pop(); check = false; }
      else if (k === 'reset') { history = [history[0]]; check = false; }
      else if (k === 'check') check = !check;
      else { const t = history.at(-1), m = L.moves(L.holes(t)[0]).find(x => x.id === v.join(':')); history.push(L.fill(t, m.term)); check = false; }
    });
    root.addEventListener('change', e => { task = +e.target.value; history = [L.start(L.parse(L.TASKS[task][1]))]; check = false; draw(); root.querySelector('select').focus(); });
  });

  register('x8_2-sort', root => {
    const names = { program: 'There is a program', classical: 'Only by truth table', false: 'Not even that' }, items = L.SORT;
    let i = 0, answer = null, right = 0;
    mount(root, () => {
      if (i === items.length) return `<h4>Program, truth table, or neither?</h4><p>You got ${right} of ${items.length}.${right === items.length ? '' : ' For the ones you missed, try to write the function on paper and see what you would need.'}</p><div class="bar">${button('Start again', null, 'data-act="reset"')}</div>`;
      const e = L.parse(items[i].src), good = L.verdictOf(e), row = L.counterRow(e);
      const table = row ? `False in the row ${Object.entries(row).map(([k, v]) => `${k} = ${v ? 'true' : 'false'}`).join(', ')}.` : 'True in every row of its truth table.';
      return `<div class="quiz"><h4>Program, truth table, or neither? (${i + 1} of ${items.length})</h4>
<p>P and Q stand for any statements. Can you write a program of this type? If not, is the statement at least true whenever you put in true or false for P and Q?</p>
<blockquote>${esc(L.show(e))}</blockquote>
<div class="bar">${Object.entries(names).map(([k, n]) => button(n, answer === k, `data-act="say:${k}"${answer ? ' disabled' : ''}`)).join('')}</div>
<div aria-live="polite">${answer ? `<p>${verdict(answer === good, answer === good ? 'Right.' : `It is “${names[good]}”.`)} ${table} ${esc(items[i].why)}</p><div class="bar">${button(i + 1 < items.length ? 'Next' : 'See result', null, 'data-act="next"')}</div>` : ''}</div></div>`;
    }, d => {
      if (d.act === 'reset') { i = right = 0; answer = null; }
      else if (d.act === 'next') { answer = null; i++; }
      else { answer = d.act.slice(4); if (answer === L.verdictOf(L.parse(items[i].src))) right++; }
    });
  });
})();
