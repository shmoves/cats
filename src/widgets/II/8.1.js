// Lecture II 8.1: F-algebras and Lambek's lemma. The logic is pure and tested in test/II/8.1.test.mjs.
window.CatsLogicII8_1 = (() => {
  /* ---- Expressions and algebras ---- */
  // A layer is ['num', n], ['add', l, r] or ['mul', l, r]. In a whole expression the holes contain expressions.
  const num = n => ['num', n], add = (l, r) => ['add', l, r], mul = (l, r) => ['mul', l, r];
  const EXPRS = [
    { name: '(2 + 3) × 4', e: mul(add(num(2), num(3)), num(4)) },
    { name: '2 + 3 × 4', e: add(num(2), mul(num(3), num(4))) },
    { name: '(7 + 8) × (0 + 6)', e: mul(add(num(7), num(8)), add(num(0), num(6))) },
    { name: '2 × (3 × (1 + 9))', e: mul(num(2), mul(num(3), add(num(1), num(9)))) },
  ];
  const holes = l => (l[0] === 'num' ? [] : l.slice(1));
  // The functor: apply f in the holes and leave the rest alone.
  const map = (f, l) => (l[0] === 'num' ? l : [l[0], f(l[1]), f(l[2])]);
  const algebra = (n, a, m) => l => (l[0] === 'num' ? n(l[1]) : (l[0] === 'add' ? a : m)(l[1], l[2]));
  const ALGEBRAS = {
    value: { name: 'value', carrier: 'ℕ', act: algebra(n => n, (l, r) => l + r, (l, r) => l * r) },
    text: { name: 'text', carrier: 'strings', act: algebra(n => String(n), (l, r) => `(${l} + ${r})`, (l, r) => `(${l} × ${r})`) },
    depth: { name: 'number of layers', carrier: 'ℕ', act: algebra(() => 1, (l, r) => Math.max(l, r) + 1, (l, r) => Math.max(l, r) + 1) },
    digit: { name: 'last digit', carrier: 'ℕ', act: algebra(n => n % 10, (l, r) => (l + r) % 10, (l, r) => (l * r) % 10) },
    zero: { name: 'is it 0?', carrier: 'Bool', act: algebra(n => n === 0, (l, r) => l && r, (l, r) => l || r) },
  };
  const evaluate = (act, e) => act(map(x => evaluate(act, x), e));
  const at = (e, path) => [...path].reduce((t, i) => t[+i + 1], e);
  const paths = (e, p = '') => [p, ...holes(e).flatMap((h, i) => paths(h, p + i))];
  const ready = (e, done, p) => !done.has(p) && holes(at(e, p)).every((_, i) => done.has(p + i));

  /* ---- The square of a homomorphism ---- */
  const val = ALGEBRAS.value.act;
  const SQUARES = [
    { name: 'last digit', m: n => n % 10, act: ALGEBRAS.digit.act, target: 'last digit',
      why: 'Later digits never influence the last one, so they may be dropped early.' },
    { name: 'is it 0?', m: n => n === 0, act: ALGEBRAS.zero.act, target: 'is it 0?',
      why: 'A sum of natural numbers is 0 if both parts are. A product is 0 if one of them is. So the answers for the parts are enough.' },
    { name: 'cut off at 5', m: n => Math.min(n, 5), act: algebra(n => Math.min(n, 5), (l, r) => Math.min(l + r, 5), (l, r) => Math.min(l * r, 5)), target: 'arithmetic that stops at 5',
      why: 'Here 5 means “5 or more”. A sum with such a part is again 5 or more, and so is a product, unless the other factor is 0.' },
    { name: 'double', m: n => 2 * n, act: val, target: 'value',
      why: 'Sums are respected, because 2(a + b) = 2a + 2b. But a number n becomes 2n on one path and stays n on the other, and in a product the 2 is counted twice.' },
    { name: 'square', m: n => n * n, act: val, target: 'value',
      why: 'Products are respected, because (ab)² = a²b². Sums are not, because the term 2ab is missing. Numbers are not either, except 0 and 1.' },
    { name: 'always 0', m: () => 0, act: val, target: 'value',
      why: 'Sums and products are respected, since 0 + 0 = 0 and 0 × 0 = 0. The only thing that fails is the numbers: the target evaluates num 7 to 7, not to 0.' },
  ];
  const square = (S, l) => {
    const down = map(S.m, l), alpha = val(l);
    return { layer: l, alpha, over: S.m(alpha), down, under: S.act(down), ok: S.m(alpha) === S.act(down) };
  };
  const layers = max => {
    const ns = Array.from({ length: max + 1 }, (_, i) => i);
    return [...ns.map(num), ...['add', 'mul'].flatMap(k => ns.flatMap(a => ns.map(b => [k, a, b])))];
  };
  const failures = (S, max = 20) => layers(max).filter(l => !square(S, l).ok);

  /* ---- Sizes: the functor as a function on numbers ---- */
  const TOO_BIG = 5000n;
  const FUNCTORS = [
    { id: 'maybe', name: '1 + X', f: x => 1n + x, fixed: () => false, fixedText: 'none', init: 'the natural numbers', why: 'one more than x is never x' },
    { id: 'id', name: 'X', f: x => x, fixed: () => true, fixedText: 'every size', init: 'the empty set' },
    { id: 'double', name: 'Bool × X', f: x => 2n * x, fixed: x => x === 0n, fixedText: 'only 0', init: 'the empty set' },
    { id: 'list', name: '1 + Bool × X', f: x => 1n + 2n * x, fixed: () => false, fixedText: 'none', init: 'the finite lists of booleans', why: '1 + 2x is always more than x' },
    { id: 'square', name: 'X × X', f: x => x * x, fixed: x => x < 2n, fixedText: '0 and 1', init: 'the empty set' },
    { id: 'tree', name: '1 + X × X', f: x => 1n + x * x, fixed: () => false, fixedText: 'none', init: 'the finite binary trees', why: '1 + x² is always more than x' },
    { id: 'const', name: '3 (constant)', f: () => 3n, fixed: x => x === 3n, fixedText: 'only 3', init: 'the set with 3 elements' },
    { id: 'power', name: 'subsets of X', f: x => 2n ** x, fixed: () => false, fixedText: 'none', init: null, why: '2 to the power x is always more than x' },
  ];
  const chain = (F, start, rounds = 6) => {
    const xs = [BigInt(start)];
    while (xs.length <= rounds) {
      const x = xs.at(-1);
      if (F.id === 'power' && x > TOO_BIG) break;
      xs.push(F.f(x));
      if (xs.at(-1) === x) break;
    }
    return { xs, settled: xs.length > 1 && xs.at(-1) === xs.at(-2) };
  };

  /* ---- Closed sets of nodes ---- */
  const NODES = [1, 2, 3, 4, 5, 6], EDGES = [[1, 2], [2, 3], [3, 2], [4, 5], [5, 4], [5, 3], [6, 5]];
  const step = S => NODES.filter(n => n === 1 || EDGES.some(([a, b]) => b === n && S.includes(a)));
  const closed = S => step(S).every(n => S.includes(n));
  const fixed = S => closed(S) && step(S).length === S.length;
  const subsets = NODES.reduce((all, n) => all.flatMap(S => [S, [...S, n]]), [[]]);
  return { EXPRS, ALGEBRAS, SQUARES, FUNCTORS, NODES, EDGES, holes, map, evaluate, at, paths, ready, square, layers, failures, chain, step, closed, fixed, subsets };
})();

(() => {
  if (!window.CatsUI) return;
  const L = window.CatsLogicII8_1, { button, mount, verdict, register } = window.CatsUI;
  const sign = { add: '+', mul: '×' };
  const showV = v => String(v);
  const showL = (l, f = showV) => `${l[0]} ${l.slice(1).map((x, i) => (l[0] === 'num' ? x : f(x))).join(' ')}`;
  const head = id => `<defs><marker id="${id}" viewBox="0 0 10 10" refX="8" refY="5" markerWidth="8" markerHeight="8" markerUnits="userSpaceOnUse" orient="auto"><path d="M1,1 L9,5 L1,9" fill="none" stroke="context-stroke" stroke-width="1.5"/></marker></defs>`;

  register('x8_1-layers', root => {
    let k = 0, alg = 'value', done = new Set(), last = null;
    const reset = () => { done = new Set(); last = null; };
    const draw = mount(root, () => {
      const { e } = L.EXPRS[k], A = L.ALGEBRAS[alg], all = L.paths(e), pos = {};
      const value = p => L.evaluate(A.act, L.at(e, p));
      let leaf = 0;
      const place = p => { const kids = L.holes(L.at(e, p)).map((_, i) => place(p + i)); return pos[p] = { x: kids.length ? (kids[0].x + kids[1].x) / 2 : leaf++ * 112, y: p.length * 78 }; };
      place('');
      const depth = Math.max(...all.map(p => p.length)), W = (leaf - 1) * 112;
      let s = '';
      for (const p of all) if (p) { const q = pos[p.slice(0, -1)], c = pos[p]; s += `<line x1="${q.x}" y1="${q.y}" x2="${c.x}" y2="${c.y}" stroke="var(--line)" stroke-width="2"${done.has(p.slice(0, -1)) ? ' opacity=".3"' : ''}/>`; }
      for (const p of all) {
        const l = L.at(e, p), d = done.has(p), used = p && done.has(p.slice(0, -1)), can = L.ready(e, done, p);
        const t = d ? showV(value(p)) : l[0] === 'num' ? `num ${l[1]}` : sign[l[0]], w = Math.max(38, t.length * 8.2 + 16), { x, y } = pos[p];
        const label = d ? `${showV(value(p))}, already evaluated` : `${showL(l, () => 'hole')}, ${can ? 'ready' : 'not ready'}`;
        s += `<g class="dot${d ? ' sel' : ''}" role="button" tabindex="0" data-dot="n${p}" aria-label="${label}"${used ? ' opacity=".35"' : ''}><rect x="${x - w / 2}" y="${y - 17}" width="${w}" height="34" rx="9" fill="${d ? 'var(--ink)' : 'var(--panel)'}" stroke="${d ? 'var(--ink)' : can ? 'var(--set)' : 'var(--soft)'}" stroke-width="${can ? 2.5 : 1.5}"${can ? '' : d ? '' : ' stroke-dasharray="4 3"'}/><text x="${x}" y="${y + 4.5}">${t}</text></g>`;
      }
      const svg = `<svg viewBox="-80 -24 ${W + 160} ${depth * 78 + 50}" style="max-width:${(W + 160) * 1.15}px;margin:auto">${s}</svg>`;
      let msg = 'Boxes with a solid orange border are ready. The dashed ones still wait for their holes.';
      if (last !== null) {
        const l = L.at(e, last.p);
        if (last.kind === 'bad') msg = `<span class="no">✗ Not yet.</span> The holes of this layer contain expressions, not elements of the carrier (${A.carrier}). α has no rule for them. Evaluate the boxes below first.`;
        else if (last.kind === 'old') msg = 'This part is evaluated already. Its layer has been replaced by one value.';
        else if (last.kind === 'one') {
          const f = L.map(x => L.evaluate(A.act, x), l), q = v => (alg === 'text' ? `“${v}”` : showV(v));
          msg = `You handed α the layer <b>${showL(f, q)}</b>, and it answered <b>${q(value(last.p))}</b>. It did not see how the numbers or texts in the holes came about.`;
          if (l[0] === 'num') msg = `You handed α the layer <b>num ${l[1]}</b>, which has no holes. It answered <b>${q(value(last.p))}</b>.`;
        } else msg = last.n === 1 ? 'One round: a single box was ready, and it is evaluated.' : `One round: all ${last.n} boxes that were ready are evaluated. Their order among each other does not matter.`;
      }
      const end = done.has('');
      return `<h4>Evaluate, one layer at a time</h4>
<p>Pick an expression and an algebra. Then click a box to hand that layer to the algebra.</p>
<div class="bar"><label>Expression: <select data-s="e">${L.EXPRS.map((x, i) => `<option value="${i}"${i === k ? ' selected' : ''}>${x.name}</option>`).join('')}</select></label></div>
<div class="bar"><span>Algebra:</span>${Object.entries(L.ALGEBRAS).map(([n, a]) => button(a.name, n === alg, `data-act="alg:${n}"`)).join('')}</div>
${svg}
<div class="bar">${button('Evaluate everything that is ready', null, `data-act="round"${end ? ' disabled' : ''}`)}${button('Start again', null, `data-act="reset"${done.size ? '' : ' disabled'}`)}</div>
<div aria-live="polite"><p>${msg}</p>${end ? `<p><b>Finished: ${showV(value(''))}.</b> The algebra was used ${all.length} times, once for each layer. Now switch the algebra: the tree stays, the answers change.</p>` : ''}</div>`;
    }, d => {
      const { e } = L.EXPRS[k];
      if (d.dot) {
        const p = d.dot.slice(1);
        if (done.has(p)) last = { kind: 'old', p };
        else if (!L.ready(e, done, p)) last = { kind: 'bad', p };
        else { done.add(p); last = { kind: 'one', p }; }
      } else if (d.act === 'round') {
        const now = L.paths(e).filter(p => L.ready(e, done, p));
        now.forEach(p => done.add(p)); last = { kind: 'round', p: '', n: now.length };
      } else if (d.act === 'reset') reset();
      else if (d.act?.startsWith('alg:')) { alg = d.act.slice(4); if (last?.kind === 'bad') last = null; }
      else return false;
    });
    root.addEventListener('change', ev => { k = +ev.target.value; reset(); draw(); root.querySelector('select').focus(); });
  });

  register('x8_1-square', root => {
    let i = 0, kind = 'mul', a = 17, b = 4;
    const nums = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 17, 20];
    const draw = mount(root, () => {
      const S = L.SQUARES[i], l = kind === 'num' ? ['num', a] : [kind, a, b], q = L.square(S, l), bad = L.failures(S), total = L.layers(20).length;
      const kinds = [...new Set(bad.map(x => x[0]))], fine = ['num', 'add', 'mul'].filter(x => !kinds.includes(x));
      const T = (x, y, t, sub) => `<text x="${x}" y="${y}" text-anchor="middle" fill="var(--ink)" style="font:600 15px var(--sans)">${t}</text><text x="${x}" y="${y + 18}" text-anchor="middle" fill="var(--soft)" style="font:12px var(--sans)">${sub}</text>`;
      const line = (d, x, y, t, c, anchor = 'middle') => `<g class="map ${c}"><path d="${d}" marker-end="url(#sq)"/><text x="${x}" y="${y}" style="font:13px var(--sans);text-anchor:${anchor}">${t}</text></g>`;
      const svg = `<svg viewBox="0 20 350 205" style="max-width:480px;margin:auto">${head('sq')}
${T(85, 45, showL(l), 'a layer over ℕ')}${T(265, 45, showV(q.alpha), 'a number')}
${T(85, 195, showL(q.down), 'a layer over the target')}
<text x="265" y="${q.ok ? 195 : 183}" text-anchor="middle" fill="${q.ok ? 'var(--good)' : 'var(--bad)'}" style="font:600 ${q.ok ? 15 : 14}px var(--sans)">${q.ok ? showV(q.over) : `right, then down: ${showV(q.over)}`}</text>
${q.ok ? '<text x="265" y="213" text-anchor="middle" fill="var(--soft)" style="font:12px var(--sans)">both paths</text>' : `<text x="265" y="203" text-anchor="middle" fill="var(--bad)" style="font:600 14px var(--sans)">down, then right: ${showV(q.under)}</text>`}
${line('M140,40 L232,40', 186, 33, 'α', '')}${line(`M150,190 L${q.ok ? 235 : 180},190`, q.ok ? 192 : 165, 183, 'β', '')}
${line('M85,72 L85,168', 92, 108, 'F m, in the holes', 'b', 'start')}${line('M265,72 L265,162', 258, 142, `m: ${S.name}`, 'b', 'end')}</svg>`;
      const sel = (n, v) => `<select data-s="${n}" aria-label="${n === 'a' ? 'first' : 'second'} number">${nums.map(x => `<option${x === v ? ' selected' : ''}>${x}</option>`).join('')}</select>`;
      return `<h4>Does the square commute?</h4>
<p>The source is always the algebra “value”. Choose a function m out of it, and then a layer.</p>
<div class="bar"><span>m:</span>${L.SQUARES.map((x, j) => button(x.name, j === i, `data-act="m:${j}"`)).join('')}</div>
<div class="bar"><span>Layer:</span>${['num', 'add', 'mul'].map(x => button(x, x === kind, `data-act="k:${x}"`)).join('')}${sel('a', a)}${kind === 'num' ? '' : sel('b', b)}</div>
<p>The target algebra β is “${S.target}”.</p>
${svg}
<ul class="checks" aria-live="polite"><li>${verdict(q.ok, q.ok ? 'For this layer, both paths give the same.' : 'For this layer, the two paths differ. One such layer is enough: m is not a homomorphism.')}</li>
<li>${bad.length ? verdict(false, `Of the ${total} layers with numbers up to 20, ${bad.length} fail. Always fine there: ${fine.length ? fine.join(' and ') : 'none of the three kinds'}. Not always: ${kinds.join(' and ')}.`) : verdict(true, `All ${total} layers with numbers up to 20 are fine. A computer check of finitely many cases is no proof, but here is the reason.`)}</li>
<li>${S.why}</li></ul>`;
    }, d => {
      if (d.act?.startsWith('m:')) i = +d.act.slice(2); else if (d.act?.startsWith('k:')) kind = d.act.slice(2); else return false;
    });
    root.addEventListener('change', e => { const n = e.target.dataset.s; if (n === 'a') a = +e.target.value; else b = +e.target.value; draw(); root.querySelector(`[data-s=${n}]`).focus(); });
  });

  register('x8_1-sizes', root => {
    let i = 0, start = 0;
    const show = x => { const t = x.toString(); return t.length > 12 ? `a number with ${t.length} digits` : t; };
    mount(root, () => {
      const F = L.FUNCTORS[i], { xs, settled } = L.chain(F, start), end = xs.at(-1), zero = L.chain(F, 0);
      let say;
      if (settled) {
        say = xs.length === 2 ? `The size ${show(end)} does not change. It is a fixed point of the size function.` : `The sizes settle at ${show(end)}.`;
        if (start === 0) say += ` We started from nothing, so this is the initial algebra: ${F.init}.`;
        else if (zero.settled && zero.xs.at(-1) === end) say += ' Starting from 0 leads to the same place.';
        else say += ` But this is not where you end up when you start from 0. The initial algebra is ${F.init}. So the start matters.`;
      } else if (F.id === 'power') say = `The sizes run away${start === 0 ? '' : ', as they do from every start'}. For the other functors that run away, one can collect everything that appears at some stage, and gets an infinite fixed point. Not here: the collection always has more subsets than elements. There is no initial algebra.`;
      else if (zero.settled) say = `The sizes run away. But if you start from 0, they stay at ${show(zero.xs.at(-1))}, and that is the initial algebra: ${F.init}. So the start matters.`;
      else say = `The sizes never settle, so no finite set is a fixed point reached in this way.${start === 0 ? ` Collect everything that appears at some stage, and you get the initial algebra: ${F.init}. It is infinite.` : ` Start from 0 to build the initial algebra, which is infinite: ${F.init}.`}`;
      return `<h4>Apply the functor again and again</h4>
<p>We only watch sizes: if X has x elements, how many has F(X)?</p>
<div class="bar"><span>F(X) =</span>${L.FUNCTORS.map((f, j) => button(f.name, j === i, `data-act="f:${j}"`)).join('')}</div>
<div class="bar"><span>Start with a set of size</span>${[0, 1, 2, 3].map(n => button(n, n === start, `data-act="s:${n}"`)).join('')}</div>
<div aria-live="polite"><p style="font-size:1.05rem"><b>${xs.map(show).join(' → ')}${settled ? '' : ' → …'}</b></p>
<p>${say}</p>
<p>Finite sizes with x = |F(X)|: <b>${F.fixedText}</b>${F.why ? `, because ${F.why}` : ''}.</p></div>`;
    }, d => { const [k, v] = (d.act ?? '').split(':'); if (k === 'f') i = +v; else if (k === 's') start = +v; else return false; });
  });

  register('x8_1-reach', root => {
    let S = [1, 2];
    const pos = { 1: [35, 60], 2: [125, 60], 3: [215, 60], 5: [215, 150], 4: [125, 150], 6: [305, 150] };
    const set = xs => (xs.length ? `{${xs.join(', ')}}` : '∅');
    mount(root, () => {
      const fS = L.step(S), missing = fS.filter(n => !S.includes(n)), lost = S.filter(n => !fS.includes(n)), closed = !missing.length, fixed = closed && !lost.length;
      let s = '';
      for (const [a, b] of L.EDGES) {
        const [x1, y1] = pos[a], [x2, y2] = pos[b], l = Math.hypot(x2 - x1, y2 - y1), ux = (x2 - x1) / l, uy = (y2 - y1) / l, two = L.EDGES.some(([p, q]) => p === b && q === a), o = two ? 7 : 0;
        s += `<g class="map${S.includes(a) ? ' a' : ''}"><path d="M${x1 + ux * 20 - uy * o},${y1 + uy * 20 + ux * o} L${x2 - ux * 22 - uy * o},${y2 - uy * 22 + ux * o}" marker-end="url(#rg)"/></g>`;
      }
      for (const n of L.NODES) s += `<g class="dot${S.includes(n) ? ' sel' : ''}" role="button" tabindex="0" aria-pressed="${S.includes(n)}" aria-label="node ${n}" data-dot="${n}"><circle cx="${pos[n][0]}" cy="${pos[n][1]}" r="18"/><text x="${pos[n][0]}" y="${pos[n][1] + 5}">${n}</text></g>`;
      const least = fixed && S.length === 3;
      return `<h4>Closed sets of nodes</h4>
<p>Node 1 is the start. Choose a set S by clicking nodes. The rule: f(S) contains the start, and every node that an arrow from S leads to.</p>
<svg viewBox="0 20 340 160" style="max-width:480px;margin:auto">${head('rg')}<text x="35" y="35" text-anchor="middle" fill="var(--soft)" style="font:12px var(--sans)">start</text>${s}</svg>
<div class="bar">${button('Replace S by f(S)', null, `data-act="step"${fixed ? ' disabled' : ''}`)}${button('S = ∅', null, 'data-act="none"')}${button('S = all', null, 'data-act="all"')}</div>
<div aria-live="polite"><p><b>S = ${set(S)}</b>, &nbsp; <b>f(S) = ${set(fS)}</b></p>
<ul class="checks"><li>${verdict(closed, closed ? 'Algebra: f(S) ⊆ S. S contains the start, and no arrow leads out of S.' : `No algebra: ${set(missing)} is in f(S) and not in S.`)}</li>
<li>${verdict(fixed, fixed ? 'Fixed point: f(S) = S.' : closed ? `No fixed point: ${set(lost)} is in S without a reason. It is not the start, and no arrow from S leads to it.` : 'No fixed point either, since f(S) and S differ.')}</li>
<li>${verdict(least, least ? 'Initial algebra: S lies in every other closed set. These are the nodes you can reach from the start.' : fixed ? 'Not the initial algebra: {1, 2, 3} is closed and smaller. The nodes 4 and 5 give each other as the reason for being here, and no path from the start leads to them.' : closed ? 'Not the initial algebra: {1, 2, 3} is closed and smaller.' : 'Not the initial algebra, since it is no algebra.')}</li></ul></div>`;
    }, d => {
      if (d.dot) { const n = +d.dot; S = S.includes(n) ? S.filter(x => x !== n) : [...S, n].sort(); }
      else if (d.act === 'step') S = L.step(S); else if (d.act === 'none') S = []; else if (d.act === 'all') S = [...L.NODES]; else return false;
    });
  });
})();
