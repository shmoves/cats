// Interactive parts of lecture III 1.2. CatsLogicIII1_2 is pure and tested in test/III/1.2.test.mjs.
window.CatsLogicIII1_2 = (() => {
  const key = v => JSON.stringify(v);

  /* ----- Polymorphic functions over a universe of two types: One = {0}, Two = {0, 1} ----- */
  const SIZES = [1, 2], range = n => Array.from({ length: n }, (_, i) => i);
  const F = {
    id: { obj: n => range(n), map: f => a => f[a] },
    pair: { obj: n => range(n).flatMap(a => range(n).map(b => [a, b])), map: f => ([a, b]) => [f[a], f[b]] },
    option: { obj: n => [null, ...range(n).map(a => [a])], map: f => v => (v ? [f[v[0]]] : null) },
  };
  const SIGNATURES = { id: ['id', 'id'], pair: ['pair', 'id'], some: ['id', 'option'], get: ['option', 'id'], copy: ['id', 'pair'], look: ['pair', 'option'] };
  // Every function between the two types is an identity or a composite of these.
  const ARROWS = [
    { name: 'pick no', from: 0, to: 1, f: [0] }, { name: 'pick yes', from: 0, to: 1, f: [1] },
    { name: 'not', from: 1, to: 1, f: [1, 0] }, { name: 'forget', from: 1, to: 0, f: [0, 0] },
  ];
  // A tuple is [entry at One, entry at Two]; an entry lists, for each input, the index of the output.
  const shape = sig => SIZES.map(n => ({ ins: F[SIGNATURES[sig][0]].obj(n), outs: F[SIGNATURES[sig][1]].obj(n) }));
  function broken(sig, tuple, arrows = ARROWS) {
    const [P, Q] = SIGNATURES[sig].map(k => F[k]), sh = shape(sig);
    return arrows.flatMap(a => {
      for (const [i, v] of sh[a.from].ins.entries()) {
        const down = Q.map(a.f)(sh[a.from].outs[tuple[a.from][i]]);
        const across = P.map(a.f)(v), j = sh[a.to].ins.findIndex(w => key(w) === key(across));
        const right = sh[a.to].outs[tuple[a.to][j]];
        if (key(down) !== key(right)) return [{ arrow: a, input: v, first: down, last: right }];
      }
      return [];
    });
  }
  function* entries(n, m) {
    if (n === 0) { yield []; return; }
    for (const rest of entries(n - 1, m)) for (let v = 0; v < m; v++) yield [...rest, v];
  }
  function* tuples(sig) {
    const [a, b] = shape(sig);
    for (const x of entries(a.ins.length, a.outs.length)) for (const y of entries(b.ins.length, b.outs.length)) yield [x, y];
  }
  function count(sig) {
    let total = 0; const natural = [];
    for (const t of tuples(sig)) { total++; if (!broken(sig, t).length) natural.push(t); }
    return { total, natural };
  }

  /* ----- Kan extensions along an inclusion of numbers into 0..n-1; values 0..top ----- */
  const falls = xs => { let last = null; for (let i = 0; i < xs.length; i++) if (xs[i] !== null) { if (last !== null && xs[i] < xs[last]) return [last, i]; last = i; } return null; };
  const lan = (d, a) => d.reduce((m, v, i) => (v !== null && i <= a ? Math.max(m, v) : m), 0);
  const ran = (d, a, top) => d.reduce((m, v, i) => (v !== null && a <= i ? Math.min(m, v) : m), top);

  /* ----- Sub-objects of a set in two stages. step[x] is where x goes overnight. ----- */
  function ask(step, today, tomorrow) {
    return { bad: step.flatMap((y, x) => (today[x] && !tomorrow[y] ? [x] : [])), when: step.map((y, x) => (today[x] ? 'now' : tomorrow[y] ? 'later' : 'never')) };
  }

  /* ----- Categories enriched in an order ----- */
  const INF = 1e9;
  const V = {
    yesno: { arrow: (x, y) => !x || y, tensor: (x, y) => x && y, unit: true, better: (x, y) => x || y, none: false },
    minutes: { arrow: (x, y) => x >= y, tensor: (x, y) => Math.min(INF, x + y), unit: 0, better: Math.min, none: INF },
    load: { arrow: (x, y) => x <= y, tensor: Math.min, unit: INF, better: Math.max, none: 0 },
  };
  function check(k, w) {
    const v = V[k], n = range(w.length);
    return { ids: n.filter(a => !v.arrow(v.unit, w[a][a])),
      comps: n.flatMap(a => n.flatMap(b => n.flatMap(c => (v.arrow(v.tensor(w[b][c], w[a][b]), w[a][c]) ? [] : [[a, b, c]])))) };
  }
  // The best enriched category that contains the given table: allow every place as a stop, one after the other.
  function close(k, w) {
    const v = V[k], n = range(w.length), r = w.map((row, a) => row.map((x, b) => (a === b ? v.better(x, v.unit) : x)));
    for (const b of n) for (const a of n) for (const c of n) r[a][c] = v.better(r[a][c], v.tensor(r[b][c], r[a][b]));
    return r;
  }
  return { F, SIGNATURES, ARROWS, shape, broken, tuples, count, falls, lan, ran, ask, INF, V, check, close };
})();

(() => {
  if (!window.CatsUI) return;
  const L = window.CatsLogicIII1_2, { list, verdict, button, mount, register } = window.CatsUI;
  const wide = 'style="width:auto;min-width:2.6rem;padding:0 .5rem"';
  const options = (pairs, now) => pairs.map(([v, t]) => `<option value="${v}"${v === now ? ' selected' : ''}>${t}</option>`).join('');
  const onSelect = (root, f) => root.addEventListener('change', e => { if (e.target.tagName === 'SELECT') f(e.target.value); });

  register('x1_2-tuple', root => {
    const label = { id: 'a → a', pair: 'a × a → a', some: 'a → Option a', get: 'Option a → a', copy: 'a → a × a', look: 'a × a → Option a' };
    const why = {
      id: 'Only the identity is left. Picking an element and then using the entry must be the same as using the entry at One and then picking, so every element stays where it is.',
      pair: 'Two are left: “take the first” and “take the second”. At Two, the value for (no, yes) decides everything else.',
      some: 'Two are left: “wrap it” and “always none”. Here the entry at One matters: it decides which of the two you get.',
      get: 'None is left. The entry at Two must answer something for none. But “not” leaves none alone and turns every answer round, so no answer is allowed.',
      copy: 'Only “make two copies” is left. Copying is forced, because an entry has no other element of an unknown type to offer.',
      look: 'Three are left: “first”, “second” and “always none”.',
    };
    const nm = (n, v) => (n === 0 ? '∗' : v ? 'yes' : 'no');
    const show = (fn, n, v) => (fn === 'id' ? nm(n, v) : fn === 'pair' ? `(${nm(n, v[0])}, ${nm(n, v[1])})` : v ? `some ${nm(n, v[0])}` : 'none');
    const zero = sig => L.shape(sig).map(s => s.ins.map(() => 0));
    let sig = 'pair', t = [[0], [0, 0, 0, 1]], open = false;
    const draw = mount(root, () => {
      const sh = L.shape(sig), [P, Q] = L.SIGNATURES[sig], bad = L.broken(sig, t), c = L.count(sig), T = ['One = {∗}', 'Two = {no, yes}'];
      const entry = n => `<div class="table"><table class="grid-table"><tr><th colspan="2">entry at ${T[n]}</th></tr>${sh[n].ins.map((v, i) => `<tr><th scope="row">${show(P, n, v)}</th><td>${sh[n].outs.length > 1 ? `<button ${wide} data-act="e${n}${i}" aria-label="value at ${show(P, n, v)} is ${show(Q, n, sh[n].outs[t[n][i]])}, press to change">${show(Q, n, sh[n].outs[t[n][i]])}</button>` : `${show(Q, n, sh[n].outs[0])} (no choice)`}</td></tr>`).join('')}</table></div>`;
      return `<h4>A polymorphic function is a tuple</h4>
<div class="bar"><label>Type: <select data-act="sig">${options(Object.entries(label), sig)}</select></label></div>
<p>There are two types in this universe, so the tuple has two entries. Press a value to change it.</p>
<div class="bar" style="align-items:flex-start;gap:1.5rem">${entry(0)}${entry(1)}</div>
<ul class="checks" aria-live="polite">${L.ARROWS.map(a => {
    const b = bad.find(x => x.arrow === a), names = ['One', 'Two'];
    return `<li>${verdict(!b, `<b>${a.name}</b> : ${names[a.from]} → ${names[a.to]}. ${b ? `From ${show(P, a.from, b.input)}: first the entry, then “${a.name}” gives ${show(Q, a.to, b.first)}. First “${a.name}”, then the entry gives ${show(Q, a.to, b.last)}.` : 'Both ways agree.'}`)}</li>`;
  }).join('')}</ul>
<p>${bad.length ? 'This is a tuple, but not a natural family: its values do not fit together.' : '<b>Natural.</b> All entries fit together.'}</p>
<div class="bar">${button(open ? 'Hide the count' : 'How many are there?', open, 'data-act="open"')}${button('Next natural one', null, 'data-act="next"')}</div>
${open ? `<p>All tuples: <b>${c.total}</b>. Natural ones: <b>${c.natural.length}</b>. ${why[sig]}</p>` : ''}`;
    }, d => {
      const a = d.act;
      if (a === 'open') open = !open;
      else if (a === 'next') {
        const ns = L.count(sig).natural;
        if (!ns.length) open = true;
        else t = structuredClone(ns[(ns.findIndex(n => JSON.stringify(n) === JSON.stringify(t)) + 1) % ns.length]);
      } else if (a?.[0] === 'e') { const n = +a[1], i = +a[2]; t[n][i] = (t[n][i] + 1) % L.shape(sig)[n].outs.length; } else return false;
    });
    onSelect(root, v => { sig = v; t = zero(sig); draw(); });
  });

  register('x1_2-kan', root => {
    const TOP = 6, N = 8, cm = v => 80 + 10 * v;
    const start = { d: [null, 1, null, null, 3, null, null, null], g: [0, 1, 2, 2, 3, 3, 4, 4] };
    let { d, g } = structuredClone(start);
    mount(root, () => {
      const df = L.falls(d), gf = L.falls(g), ages = [...Array(N).keys()], age = i => i + 1;
      const lo = ages.map(a => L.lan(d, a)), hi = ages.map(a => L.ran(d, a, TOP));
      const over = ages.filter(i => d[i] !== null && g[i] > d[i]), under = ages.filter(i => d[i] !== null && g[i] < d[i]);
      const above = ages.filter(i => g[i] > hi[i]), below = ages.filter(i => g[i] < lo[i]);
      const msg = df ? `<p>${verdict(false, `The measurements fall from ${cm(d[df[0]])} at age ${age(df[0])} to ${cm(d[df[1]])} at age ${age(df[1])}. Then D does not preserve the order, so it is not a functor, and there is nothing to extend.`)}</p>`
        : gf ? `<p>${verdict(false, `Your guess G falls from ${cm(g[gf[0]])} at age ${age(gf[0])} to ${cm(g[gf[1]])} at age ${age(gf[1])}. It does not preserve the order, so it is not a functor.`)}</p>`
          : `<ul class="checks"><li>${verdict(!over.length, over.length ? `G ∘ K ≤ D fails at age ${list(over.map(age))}, where G is above the measurement.` : 'G ∘ K ≤ D: no measurement is exceeded.')}<br>${verdict(!above.length, above.length ? `G ≤ Ran fails at age ${list(above.map(age))}.` : 'G ≤ Ran at every age.')}</li>
<li>${verdict(!under.length, under.length ? `D ≤ G ∘ K fails at age ${list(under.map(age))}, where G is below the measurement.` : 'D ≤ G ∘ K: G reaches every measurement.')}<br>${verdict(!below.length, below.length ? `Lan ≤ G fails at age ${list(below.map(age))}.` : 'Lan ≤ G at every age.')}</li></ul>
<p>The two lines of each pair always agree. ${!over.length && !above.length && !under.length && !below.length ? 'Now all four hold: G hits every measurement and stays between the two extensions.' : 'The first line looks only at the measured ages, the second at all ages.'}</p>`;
      return `<h4>What do a few measurements say about the rest?</h4>
<p>A child was measured at some ages, and children do not shrink. The scale goes from 80 to 140 cm. Press a measurement or a guess to change it.</p>
<div class="table"><table class="grid-table"><tr><th>age</th><th>measured D</th><th>at least: Lan</th><th>at most: Ran</th><th>your guess G</th></tr>
${ages.map(i => `<tr><th scope="row">${age(i)}</th><td><button ${wide} data-act="d${i}" aria-label="measured at age ${age(i)}: ${d[i] === null ? 'nothing' : cm(d[i])}, press to change">${d[i] === null ? '–' : cm(d[i])}</button></td><td>${df ? '' : cm(lo[i])}</td><td>${df ? '' : cm(hi[i])}</td><td class="${!df && !gf && (g[i] > hi[i] || g[i] < lo[i]) ? 'clash' : ''}"><button ${wide} data-act="g${i}" aria-label="guess at age ${age(i)}: ${cm(g[i])}, press to change">${cm(g[i])}</button></td></tr>`).join('')}</table></div>
<div class="bar">${button('Let G = Lan', null, 'data-act="lan"')}${button('Let G = Ran', null, 'data-act="ran"')}${button('Start again', null, 'data-act="reset"')}</div>
<div aria-live="polite">${msg}</div>`;
    }, e => {
      const a = e.act, i = +a?.slice(1), up = v => (v === null ? 0 : v === TOP ? null : v + 1);
      if (a === 'reset') ({ d, g } = structuredClone(start));
      else if (a === 'lan') { if (L.falls(d)) return false; g = g.map((_, x) => L.lan(d, x)); }
      else if (a === 'ran') { if (L.falls(d)) return false; g = g.map((_, x) => L.ran(d, x, TOP)); }
      else if (a?.[0] === 'd') d[i] = up(d[i]);
      else if (a?.[0] === 'g') g[i] = (g[i] + 1) % (TOP + 1);
      else return false;
    });
  });

  register('x1_2-stages', root => {
    const X = ['Ann', 'Ben', 'Cem'], Y = [...X, 'Dora'], step = [0, 1, 2];
    const start = { a: [true, false, false], b: [true, true, false, true] };
    let { a, b } = structuredClone(start);
    mount(root, () => {
      const r = L.ask(step, a, b), changing = r.when.flatMap((w, x) => (w === 'later' ? [X[x]] : []));
      const cell = (k, i, on, who, when) => `<td class="${k === 'a' && r.bad.includes(i) ? 'clash' : on ? 'hot' : ''}"><button ${wide} data-act="${k}${i}" aria-pressed="${on}" aria-label="${who} ${on ? 'is' : 'is not'} a member ${when}, press to change">${on ? 'in' : 'out'}</button></td>`;
      return `<h4>Who is a member, and since when?</h4>
<p>Ann, Ben and Cem are here today. Dora arrives overnight. Choose the members of a club that nobody can leave.</p>
<div class="table"><table class="grid-table"><tr><th></th>${Y.map(n => `<th scope="col">${n}</th>`).join('')}</tr>
<tr><th scope="row">today</th>${X.map((n, i) => cell('a', i, a[i], n, 'today')).join('')}<td>–</td></tr>
<tr><th scope="row">tomorrow</th>${Y.map((n, i) => cell('b', i, b[i], n, 'tomorrow')).join('')}</tr>
${r.bad.length ? '' : `<tr><th scope="row">asked today, Ω says</th>${r.when.map(w => `<td><b>${w}</b></td>`).join('')}<td>–</td></tr><tr><th scope="row">asked tomorrow</th>${b.map(v => `<td>${v ? 'yes' : 'no'}</td>`).join('')}</tr>`}</table></div>
<div class="bar">${button('Start again', null, 'data-act="reset"')}</div>
<div aria-live="polite">${r.bad.length ? `<p>${verdict(false, `Not a sub-object: ${list(r.bad.map(x => X[x]))} ${r.bad.length > 1 ? 'are members' : 'is a member'} today and not tomorrow. The night has nowhere to send ${r.bad.length > 1 ? 'these memberships' : 'this membership'}.`)}</p>`
    : `<p>${verdict(true, 'A sub-object. Today there are three possible answers, tomorrow two.')}</p><p>${changing.length ? `<b>Yes and no are not enough here.</b> For ${list(changing)} the answer today is neither “yes” (not a member yet) nor a “no” that stays true. A yes/no answer that the night does not change could not describe this club.` : 'In this club nobody’s answer changes overnight. For such clubs yes and no would be enough. Let Ben join only tomorrow to see the third answer.'}</p>`}</div>`;
    }, d => {
      const k = d.act?.[0], i = +d.act?.slice(1);
      if (d.act === 'reset') ({ a, b } = structuredClone(start));
      else if (k === 'a') a[i] = !a[i];
      else if (k === 'b') b[i] = !b[i];
      else return false;
    });
  });

  register('x1_2-enriched', root => {
    const P = ['Home', 'Lab', 'Shop'], I = L.INF;
    const S = {
      yesno: { label: 'yes or no', vals: [false, true], show: v => (v ? 'yes' : 'no'), start: [[true, true, false], [false, true, true], [false, false, true]], q: 'Is there a way from the row to the column?', id: a => `the unit is “yes”, so ${a} must be reachable from ${a}`, comp: (x, y, z) => `“yes” there and “yes” on must give “yes” directly, but the table says “no”`, done: 'A <b>preorder</b>: composition is transitivity, the identity is reflexivity.', fix: 'reachability' },
      minutes: { label: 'minutes', vals: [0, 5, 10, 20, 30, I], show: v => (v === I ? '∞' : String(v)), start: [[0, 5, 30], [I, 0, 10], [I, I, 0]], q: 'How many minutes from the row to the column?', id: a => `the unit is 0, so staying at ${a} must take 0 minutes`, comp: (x, y, z) => `${x} + ${y} minutes would do, but the table says ${z}`, done: 'A table of <b>distances</b>: composition is the triangle inequality, the identity is distance 0 to yourself.', fix: 'shortest times' },
      load: { label: 'tons a truck may carry', vals: [0, 3, 7, 12, 40, I], show: v => (v === I ? '∞' : String(v)), start: [[I, 12, 3], [12, I, 7], [0, 7, I]], q: 'How heavy may a truck be to get from the row to the column?', id: a => `the unit is ∞, so at ${a} a truck of any weight may stay`, comp: (x, y, z) => `the weaker of ${x} and ${y} tons gets through, but the table says ${z}`, done: 'A table of <b>load limits</b>: a detour is as good as its weakest road, and the table already knows every detour.', fix: 'strongest routes' },
    };
    let k = 'minutes', w = structuredClone(S.minutes.start);
    const draw = mount(root, () => {
      const s = S[k], r = L.check(k, w), n = r.ids.length + r.comps.length;
      return `<h4>One definition, three meanings</h4>
<div class="bar"><label>Between two places there is: <select data-act="v">${options(Object.entries(S).map(([a, b]) => [a, b.label]), k)}</select></label></div>
<p>${s.q} Press a value to change it.</p>
<div class="table"><table class="grid-table"><tr><th>from \\ to</th>${P.map(p => `<th scope="col">${p}</th>`).join('')}</tr>${w.map((row, a) => `<tr><th scope="row">${P[a]}</th>${row.map((v, b) => `<td class="${r.comps.some(c => c[0] === a && c[2] === b) || (a === b && r.ids.includes(a)) ? 'clash' : ''}"><button ${wide} data-act="c${a}${b}" aria-label="from ${P[a]} to ${P[b]}: ${s.show(v)}, press to change">${s.show(v)}</button></td>`).join('')}</tr>`).join('')}</table></div>
<div class="bar">${button('Fill in the best routes', null, 'data-act="close"')}${button('Start again', null, 'data-act="reset"')}</div>
<ul class="checks" aria-live="polite">
<li>${verdict(!r.ids.length, r.ids.length ? `Identity missing: ${s.id(P[r.ids[0]])}.` : 'An identity at every place.')}</li>
<li>${verdict(!r.comps.length, r.comps.length ? `Composition missing in ${r.comps.length} ${r.comps.length > 1 ? 'cases' : 'case'}. ${(([a, b, c]) => `From ${P[a]} by way of ${P[b]} to ${P[c]}: ${s.comp(s.show(w[a][b]), s.show(w[b][c]), s.show(w[a][c]))}.`)(r.comps[0])}` : 'Composition: no detour beats the direct entry.')}</li></ul>
<p>${n ? `Not an enriched category yet. “Fill in the best routes” computes ${s.fix}, with the same few lines of code for all three meanings.` : s.done}</p>`;
    }, d => {
      const a = d.act;
      if (a === 'close') w = L.close(k, w);
      else if (a === 'reset') w = structuredClone(S[k].start);
      else if (a?.[0] === 'c') { const i = +a[1], j = +a[2], vs = S[k].vals; w[i][j] = vs[(vs.indexOf(w[i][j]) + 1) % vs.length]; } else return false;
    });
    onSelect(root, v => { k = v; w = structuredClone(S[k].start); draw(); });
  });
})();
