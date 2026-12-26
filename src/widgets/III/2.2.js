// Interactive parts of lecture III 2.2. CatsLogicIII2_2 is pure and tested in test/III/2.2.test.mjs.
window.CatsLogicIII2_2 = (() => {
  // Values: a number, an array (List), { some } or { none } (Option).
  const some = v => ({ some: v }), none = { none: true };
  const map = (f, v) => (Array.isArray(v) ? v.map(f) : v.none ? none : some(f(v.some)));
  const lift = (f, depth) => (depth ? v => map(lift(f, depth - 1), v) : f);
  const show = (v, top = true) => (typeof v === 'number' ? String(v) : Array.isArray(v) ? `[${v.map(x => show(x)).join(', ')}]` : v.none ? 'none' : top ? `some ${show(v.some, false)}` : `(some ${show(v.some, false)})`);
  const same = (a, b) => JSON.stringify(a) === JSON.stringify(b);

  /* ----- Two dots on two strings ----- */
  // The dictionary order: compare entry by entry; what is missing comes first.
  const list = v => (typeof v === 'number' ? v : Array.isArray(v) ? v : v.none ? [] : [v.some]);
  const cmp = (a, b) => {
    a = list(a); b = list(b);
    if (typeof a === 'number') return a - b;
    for (let i = 0; i < Math.min(a.length, b.length); i++) { const c = cmp(a[i], b[i]); if (c) return c; }
    return a.length - b.length;
  };
  const ALPHA = {
    rev: { to: 'L', run: xs => [...xs].reverse(), says: 'reverses a row' },
    tl: { to: 'L', run: xs => xs.slice(1), says: 'drops the first entry of a row' },
    hd: { to: 'O', run: xs => (xs.length ? some(xs[0]) : none), says: 'the first entry of a row, if any' },
  };
  const BETA = {
    hd: { to: 'O', natural: true, run: ALPHA.hd.run, says: 'the first row, if any' },
    rev: { to: 'L', natural: true, run: ALPHA.rev.run, says: 'reverses the order of the rows' },
    lw: { to: 'O', natural: false, run: xs => (xs.length ? some(xs.reduce((a, b) => (cmp(a, b) < 0 ? b : a))) : none), says: 'the row that comes last in the dictionary' },
  };
  const INPUTS = [[[1, 9], [5, 2]], [[3, 1, 2], [3, 4]], [[], [7, 8]], [[4, 6], [4, 6, 1]]];
  // height: 'alpha' = α lower, 'level' = same height, 'beta' = β lower
  function twoDots(a, b, height, input) {
    const A = ALPHA[a], B = BETA[b], dotA = `[${a}: L -> ${A.to}]`, dotB = `[${b}: L -> ${B.to}]`;
    const layers = { alpha: [`L ${dotA}`, `${dotB} ${A.to}`], level: [`${dotB} ${dotA}`], beta: [`${dotB} L`, `${B.to} ${dotA}`] }[height];
    const inner = lift(A.run, 1)(input), viaA = B.run(inner), outer = B.run(input), viaB = lift(A.run, 1)(outer);
    const formula = { alpha: `(${b} ⋆ ${A.to}) · (L ⋆ ${a})`, level: `${b} ⋆ ${a}`, beta: `(${B.to} ⋆ ${a}) · (${b} ⋆ L)` }[height];
    return { text: `functor L : T -> T\nfunctor O : T -> T\nstart L L\n${layers.join('\n')}`, formula, inner, outer, viaA, viaB, agree: same(viaA, viaB) };
  }

  /* ----- Pictures made of η and μ: one dot on every level ----- */
  // A dot is [kind, p]: η makes a string at place p, μ joins the strings p and p + 1. Level 0 is the lowest.
  const IN = { η: 0, μ: 2 };
  const widths = (n, dots) => dots.reduce((w, [k]) => [...w, w.at(-1) + 1 - IN[k]], [n]);
  const legal = (n, dots) => { const w = widths(n, dots); return dots.every(([k, p], i) => p >= 0 && p + IN[k] <= w[i]); };
  const Ts = k => Array(k).fill('T');
  function picture(n, dots) {
    const w = widths(n, dots);
    return `start ${Ts(n).join(' ')}\n${dots.map(([k, p], i) => [...Ts(p), k === 'η' ? '[η: -> T]' : '[μ: T T -> T]', ...Ts(w[i] - p - IN[k])].join(' ')).join('\n')}`;
  }
  const layer = (w, [k, p]) => [...Ts(p), k, ...Ts(w - p - IN[k])].join(' ⋆ ');
  function formula(n, dots) {
    if (!dots.length) return n === 1 ? 'id_T' : 'nothing happens';
    const w = widths(n, dots);
    return dots.map((d, i) => layer(w[i], d)).reverse().map(s => (dots.length > 1 && s.includes('⋆') ? `(${s})` : s)).join(' · ');
  }
  const RUN = { η: x => [x], μ: xss => xss.flat() };
  const values = (n, dots, start) => dots.reduce((vs, [k, p]) => [...vs, lift(RUN[k], p)(vs.at(-1))], [start]);
  const START = [5, [1, 2], [[1, 2], [3]], [[[1], [2, 3]], [[4]]], [[[[1], [2]], [[3]]], [[[4, 5]]]]];

  // Two neighbouring levels admit exactly one move.
  const MOVES = { slide: 'Slide', left: 'Left unit law', right: 'Right unit law', assoc: 'Associativity' };
  function move(dots, i) {
    const [[a, p], [b, q]] = [dots[i], dots[i + 1]], put = (...ds) => [...dots.slice(0, i), ...ds, ...dots.slice(i + 2)];
    if (a === 'η' && b === 'μ' && q === p) return { name: 'left', dots: put() };
    if (a === 'η' && b === 'μ' && q === p - 1) return { name: 'right', dots: put() };
    if (a === 'μ' && b === 'μ' && q === p) return { name: 'assoc', dots: put(['μ', p + 1], ['μ', p]) };
    if (a === 'μ' && b === 'μ' && q === p - 1) return { name: 'assoc', dots: put(['μ', q], ['μ', q]) };
    // No common string: the upper dot is completely to the left or completely to the right.
    return { name: 'slide', dots: q + IN[b] <= p ? put([b, q], [a, p + 1 - IN[b]]) : put([b, q - 1 + IN[a]], [a, p]) };
  }
  function whyNot(dots, i, said) {
    const { name } = move(dots, i), [a] = dots[i], [b] = dots[i + 1], both = `${a} and ${b}`;
    if (name === 'slide') return said === 'assoc'
      ? (a === 'μ' && b === 'μ' ? 'Associativity is about two joins of which one feeds the other. These two have no string in common.' : `Associativity is about two dots μ. Here you have ${both}.`)
      : a === 'η' && b === 'μ' ? 'A stub η is absorbed only by the join μ into which its own string runs. This μ takes other strings.'
      : a === 'η' || b === 'η' ? `A unit law needs an η whose string runs up into a μ. Here the lower dot is ${a} and the upper one is ${b}, and they are not connected.` : 'A unit law needs an η. There is none on these two levels.';
    if (said === 'slide') return `These two dots are connected: the string that leaves the lower ${a} runs into the upper ${b}. A dot cannot slide past the end of its own string.`;
    if (name === 'assoc') return 'A unit law needs an η. There is none on these two levels.';
    if (said === 'assoc') return `Associativity is about two dots μ. Here you have ${both}.`;
    return name === 'left' ? 'You have the right idea, but look at the side: the string from η arrives at μ from the left.' : 'You have the right idea, but look at the side: the string from η arrives at μ from the right.';
  }
  const TASKS = [
    { name: 'A stub', n: 1, from: [['η', 1], ['μ', 0]], to: [], end: 'One law, and the two dots are gone. This is the picture that he “pulls” in the lecture.' },
    { name: 'A stub in the way', n: 2, from: [['η', 2], ['μ', 0], ['μ', 0]], to: [['μ', 0]], end: 'The unit law needs η and its μ on neighbouring levels. A slide brings them together.' },
    { name: 'Between two strings', n: 2, from: [['η', 1], ['μ', 1], ['μ', 0]], to: [['μ', 0]], end: 'There are two ways: absorb the stub at once, or use associativity first and then the other unit law. Undo and try the second one.' },
    { name: 'Two stubs', n: 0, from: [['η', 0], ['η', 1], ['μ', 0]], to: [['η', 0]], end: 'Either stub can be absorbed by the other. Which unit law you need depends on which one is lower.' },
    { name: 'Three strings', n: 3, from: [['μ', 0], ['μ', 0]], to: [['μ', 1], ['μ', 0]], end: 'This is the law of associativity itself. No sliding is involved, because the two dots are connected.' },
    { name: 'Four strings', n: 4, from: [['μ', 0], ['μ', 0], ['μ', 0]], to: [['μ', 2], ['μ', 1], ['μ', 0]], end: 'Associativity was used twice, and between the two uses the joins had to change their heights. Drawings hide this slide; formulas do not.' },
  ];

  /* ----- Which reason? ----- */
  const REASONS = { slide: 'sliding', left: 'left unit law', right: 'right unit law', assoc: 'associativity', no: 'not equal' };
  const eq = (a, b) => `start ${a.join('\n')}\n= ?\nstart ${b.join('\n')}`;
  const F4 = 'functor F : C -> D\nfunctor F′ : C -> D\nfunctor G : D -> E\nfunctor G′ : D -> E\n';
  const ROUNDS = [
    { text: F4 + eq(['G F', 'G [α: F -> F′]', '[β: G -> G′] F′'], ['G F', '[β: G -> G′] F', 'G′ [α: F -> F′]']), answer: 'slide', why: 'Two dots on two strings. The square of β at the arrows α<sub>a</sub> says that both heights mean β ⋆ α.' },
    { text: eq(['T', '[η: -> T] T'], ['T', 'T [η: -> T]']), answer: 'no', start: 1, why: 'There is no μ here, so no law applies. For lists, the left picture wraps the whole list and the right one wraps every entry.' },
    { text: eq(['T T', 'T T [η: -> T]', 'T [μ: T T -> T]'], ['T T']), answer: 'right', start: 2, why: 'The string from η arrives at μ from the right. The bare string T on the far left takes no part.' },
    { text: eq(['T T T', '[μ: T T -> T] T'], ['T T T', 'T [μ: T T -> T]']), answer: 'no', start: 3, why: 'This looks like associativity, but the law speaks about the pictures <i>after one more μ</i>. With two strings left, the results are different.' },
    { text: eq(['T T T T', '[μ: T T -> T] T T', 'T [μ: T T -> T]'], ['T T T T', 'T T [μ: T T -> T]', '[μ: T T -> T] T']), answer: 'slide', start: 4, why: 'The two joins have no string in common. No law of the monad is needed, only that μ is natural.' },
    { text: eq(['T T', 'T [η: -> T] T', 'T [μ: T T -> T]'], ['T T']), answer: 'left', start: 2, why: 'The new string is in the middle, and the μ takes it together with the string on its right. So η arrives from the left.' },
    { text: eq(['T T', 'T [rev: T -> T]', '[μ: T T -> T]'], ['T T', '[μ: T T -> T]', '[rev: T -> T]']), answer: 'no', start: 2, why: 'rev cannot slide past μ: it sits on a string that ends there. Reversing every row is not the same as reversing the joined list.' },
    { text: eq(['T T T', '[μ: T T -> T] T', '[μ: T T -> T]'], ['T T T', 'T [μ: T T -> T]', '[μ: T T -> T]']), answer: 'assoc', start: 3, why: 'Two connected joins, and the lower one changes from the left input of the upper one to the right input.' },
    { text: eq(['T', '[η: -> T] T', 'T [rev: T -> T]'], ['T', '[rev: T -> T]', '[η: -> T] T']), answer: 'slide', start: 1, why: 'The dot rev is on the old string, η on the new one. They are not connected, so they may change their heights.' },
  ];
  const DOTS = { ...RUN, rev: xs => [...xs].reverse() };
  // The value at the top of a picture whose strings are all List.
  const evaluate = (panel, start) => panel.layers.reduce((v, cells) => {
    let at = 0;
    // From left to right: the strings that pass stay outside of everything on their right.
    for (const c of cells) { if (!c.wire) v = lift(DOTS[c.name], at)(v); at += c.wire ? 1 : c.out.length; }
    return v;
  }, start);

  return { show, same, ALPHA, BETA, INPUTS, twoDots, widths, legal, picture, formula, values, START, MOVES, move, whyNot, TASKS, REASONS, ROUNDS, evaluate };
})();

(() => {
  if (!window.CatsUI) return;
  const L = window.CatsLogicIII2_2, { button, mount, register } = window.CatsUI, draw = t => window.CatsStrings.render(t);
  const code = v => `<code>${v}</code>`, center = (html, w = 22) => `<div style="display:grid;grid-template-columns:minmax(0,${w}rem);justify-content:center;justify-items:center">${html}</div>`;

  register('x2_2-slide', root => {
    let a = 'rev', b = 'hd', h = 'alpha', n = 0;
    mount(root, () => {
      const input = L.INPUTS[n], r = L.twoDots(a, b, h, input), s = L.show, B = L.BETA[b];
      const row = (level, strip, v) => `<tr><td>${level}</td><td>${strip}</td><td>${code(s(v))}</td></tr>`;
      const oa = L.ALPHA[a].to, ob = B.to, rows = {
        alpha: [row('top', `${ob} ${oa}`, r.viaA), row(`after ${a}`, `L ${oa}`, r.inner), row('bottom', 'L L', input)],
        beta: [row('top', `${ob} ${oa}`, r.viaB), row(`after ${b}`, `${ob} L`, r.outer), row('bottom', 'L L', input)],
        level: r.agree ? [row('top', `${ob} ${oa}`, r.viaA), row('bottom', 'L L', input)]
          : [row(`top, if ${a} is first`, `${ob} ${oa}`, r.viaA), row(`top, if ${b} is first`, `${ob} ${oa}`, r.viaB), row('bottom', 'L L', input)],
      }[h];
      const text = r.agree
        ? `<span class="ok">✓</span> Both orders end with ${code(s(r.viaA))}. ${B.natural ? `This holds for every input, because ${b} is natural: it moves rows without looking into them.` : 'But that is luck. lw looks into the rows, so nothing guarantees it. Try other rows or another dot.'}`
        : `<span class="no">✗</span> The orders disagree: ${code(s(r.viaA))} if ${a} is first, ${code(s(r.viaB))} if lw is first. lw compares the rows by their contents, and ${a} changes the contents. ${h === 'level' ? '<b>So this picture has no meaning.</b>' : 'So lw may not slide, and it should not be drawn as a dot at all.'}`;
      return `<h4>Slide the dots</h4>
<p>Two strings L = List: a value is a list of rows. Choose the dots, then change their heights.</p>
<div class="bar"><span>Left string:</span>${Object.keys(L.BETA).map(k => button(k === 'lw' ? 'lw (not natural)' : k, k === b, `data-act="b:${k}"`)).join('')}</div>
<div class="bar"><span>Right string:</span>${Object.keys(L.ALPHA).map(k => button(k, k === a, `data-act="a:${k}"`)).join('')}</div>
<div class="bar"><span>Heights:</span>${[['alpha', `${a} lower`], ['level', 'level'], ['beta', `${b} lower`]].map(([k, t]) => button(t + (a === b && k !== 'level' ? (k === 'alpha' ? ' (right)' : ' (left)') : ''), k === h, `data-act="h:${k}"`)).join('')}</div>
<div class="bar"><span>Rows:</span>${L.INPUTS.map((v, i) => button(`<code style="background:none;color:inherit;padding:0">${s(v)}</code>`, i === n, `data-act="n:${i}"`)).join('')}</div>
<div class="cols"><div>${center(draw(r.text), 18)}</div>
<div aria-live="polite"><p><b>${r.formula}</b></p><div class="table"><table><tr><th>Height</th><th>Strip</th><th>Value</th></tr>${rows.join('')}</table></div><p>${text}</p></div></div>
<p>Left string: ${b} = ${B.says}. Right string: ${a} = ${L.ALPHA[a].says}.</p>`;
    }, d => {
      if (!d.act) return false;
      const [k, v] = d.act.split(':');
      if (k === 'a') a = v; else if (k === 'b') b = v; else if (k === 'h') h = v; else n = +v;
    });
  });

  register('x2_2-reduce', root => {
    let t = 0, past = [], at = 0, note = '', used = [];
    const start = i => { t = i; past = [L.TASKS[i].from]; at = 0; note = ''; used = []; };
    start(0);
    mount(root, () => {
      const T = L.TASKS[t], dots = past.at(-1), done = L.same(dots, T.to), vs = L.values(T.n, dots, L.START[T.n]), levels = dots.length;
      at = Math.max(0, Math.min(at, levels - 2));
      const rows = vs.map((v, i) => `<tr><td>${i === 0 ? 'bottom' : `after level ${i} (${dots[i - 1][0]})`}</td><td>${code(L.show(v))}</td></tr>`).reverse().join('');
      return `<h4>Pull the strings</h4>
<p>Turn the left picture into the right one. Choose two neighbouring levels, then say why they may be changed. Level 1 is the lowest dot.</p>
<div class="bar">${L.TASKS.map((x, i) => button(x.name, i === t, `data-act="task:${i}"`)).join('')}</div>
<div class="cols"><div><p style="text-align:center"><b>Now</b></p>${center(draw(L.picture(T.n, dots)), 17)}</div><div><p style="text-align:center"><b>Goal</b></p>${center(draw(L.picture(T.n, T.to)), 17)}</div></div>
<div aria-live="polite"><p style="text-align:center"><b>${L.formula(T.n, dots).replace('id_T', 'id<sub>T</sub>')}</b></p>
${done ? `<p><span class="ok">✓ Done, in ${used.length} ${used.length === 1 ? 'move' : 'moves'}</span>: ${used.map(k => L.MOVES[k].toLowerCase()).join(', ')}. ${T.end}</p>`
  : `<div class="bar"><span>Levels:</span>${Array.from({ length: Math.max(0, levels - 1) }, (_, i) => button(`${i + 1} and ${i + 2}`, i === at, `data-act="at:${i}"`)).join('')}</div>
<div class="bar"><span>Reason:</span>${Object.entries(L.MOVES).map(([k, x]) => button(x, null, `data-act="do:${k}"${levels < 2 ? ' disabled' : ''}`)).join('')}</div>`}
${note ? `<p>${note}</p>` : ''}</div>
<div class="bar">${button('Undo', null, `data-act="undo"${past.length > 1 ? '' : ' disabled'}`)}${button('Start again', null, `data-act="task:${t}"`)}</div>
<div class="table"><table><tr><th>Height</th><th>Value, if T is List</th></tr>${rows}</table></div>
<p>The value at the top stays the same in every move. The values in the middle may change.</p>`;
    }, d => {
      if (!d.act) return false;
      const [k, v] = d.act.split(':'), dots = past.at(-1);
      if (k === 'task') return start(+v);
      note = '';
      if (k === 'undo') { past.pop(); used.pop(); }
      else if (k === 'at') at = +v;
      else {
        const m = L.move(dots, at);
        if (m.name === v) { past.push(m.dots); used.push(v); note = `<span class="ok">✓</span> ${L.MOVES[v]}, on levels ${at + 1} and ${at + 2}.`; }
        else note = `<span class="no">✗ ${L.MOVES[v]}:</span> ${L.whyNot(dots, at, v)}`;
      }
    });
  });

  register('x2_2-reason', root => {
    let i = 0, tried = [], score = 0, done = false;
    mount(root, () => {
      const N = L.ROUNDS.length;
      if (done) return `<h4>Which reason?</h4><p aria-live="polite">You found ${score} of ${N} at the first try.${score < N ? ' For the others, ask first: are the two dots connected by a string?' : ''}</p><div class="bar">${button('Start again', null, 'data-act="reset"')}</div>`;
      const q = L.ROUNDS[i], ok = tried.includes(q.answer);
      const panels = window.CatsStrings.parse(q.text).panels, val = q.start ? panels.map(p => L.show(L.evaluate(p, L.START[q.start]))) : null;
      return `<h4>Which reason? (${i + 1} of ${N})</h4><p>Are the two pictures equal, and if so, why? T is a monad; if you like, think of lists.</p>
${center(draw(q.text), 30)}
<div class="bar">${Object.entries(L.REASONS).map(([k, x]) => button(x, tried.includes(k), `data-act="try:${k}"${ok || tried.includes(k) ? ' disabled' : ''}`)).join('')}</div>
<div aria-live="polite">${ok ? `<p><span class="ok">✓ ${L.REASONS[q.answer]}.</span> ${q.why}</p>${val ? `<p>For lists, ${code(L.show(L.START[q.start]))} goes to ${code(val[0])} on the left and to ${code(val[1])} on the right.</p>` : ''}<div class="bar">${button(i + 1 < N ? 'Next' : 'See result', null, 'data-act="next"')}</div>`
  : tried.length ? `<p><span class="no">✗ Not ${tried.at(-1) === 'no' ? 'right: they are equal' : tried.at(-1) === 'slide' ? 'sliding' : `the ${L.REASONS[tried.at(-1)]}`.replace('the associativity', 'associativity')}.</span> ${tried.at(-1) === 'slide' ? 'Two dots may slide past each other only if no string joins them, and sliding never removes a dot.' : tried.at(-1) === 'no' ? 'There is a reason. Look for the dots that differ.' : tried.at(-1) === 'assoc' ? 'Associativity needs two dots μ on each side, the lower one feeding the upper one.' : 'This law needs an η whose string runs into a μ from this side, and it removes both dots.'}</p>` : ''}</div>`;
    }, d => {
      if (!d.act) return false;
      if (d.act === 'reset') { i = score = 0; tried = []; done = false; }
      else if (d.act === 'next') { tried = []; if (++i === L.ROUNDS.length) { done = true; i = 0; } }
      else { const k = d.act.slice(4); if (k === L.ROUNDS[i].answer && !tried.length) score++; tried.push(k); }
    });
  });
})();
