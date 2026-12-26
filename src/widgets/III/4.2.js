// Lecture III 4.2: algebras of a monad. Pure logic first, tested in test/III/4.2.test.mjs.
window.CatsLogicIII4_2 = (() => {
  const same = (x, y) => JSON.stringify(x) === JSON.stringify(y);

  /* ---- Cutting a list ---- */
  // cuts[i] is the number of cuts before letter i, and the last entry counts those after the last letter.
  const cut = (letters, cuts) => {
    const parts = [[]];
    cuts.forEach((k, i) => { for (let j = 0; j < k; j++) parts.push([]); if (i < letters.length) parts.at(-1).push(letters[i]); });
    return parts;
  };
  const bracket = s => (s.includes(' · ') && !s.startsWith('σ') ? `(${s})` : s);
  // The value of a list for an algebra that obeys the first law: e, x, x · y, or σ[…] for longer lists.
  const value = xs => (xs.length === 0 ? 'e' : xs.length === 1 ? xs[0] : xs.length === 2 ? `${bracket(xs[0])} · ${bracket(xs[1])}` : `σ[${xs.join(', ')}]`);
  const inside = parts => value(parts.map(value));
  const LAWS = [['e · x', 'x', 'the left unit law'], ['x · e', 'x', 'the right unit law'], ['(x · y) · z', 'x · (y · z)', 'associativity']];
  const nameOf = (p, q) => LAWS.find(([a, b]) => (p === a && q === b) || (p === b && q === a))?.[2] ?? null;
  const sum = xs => xs.reduce((a, b) => a + b, 0);
  const minus = xs => xs.reduceRight((r, x) => x - r, 0);
  const TESTS = [
    { id: 'sum', name: 'sum', f: sum, vals: { x: 5, y: 3, z: 1, w: 2 }, lawful: true },
    { id: 'join', name: 'join words', f: xs => xs.join(''), vals: { x: 'ab', y: 'c', z: 'd', w: 'ef' }, lawful: true },
    { id: 'first', name: 'first, or 0', f: xs => xs[0] ?? 0, vals: { x: 5, y: 3, z: 1, w: 2 }, lawful: false },
    { id: 'minus', name: 'subtract from the right', f: minus, vals: { x: 5, y: 3, z: 1, w: 2 }, lawful: false },
    { id: 'avg', name: 'average, or 0', f: xs => (xs.length ? sum(xs) / xs.length : 0), vals: { x: 8, y: 4, z: 2, w: 6 }, lawful: false },
  ];
  const run = (t, parts) => t.f(parts.map(p => t.f(p.map(l => t.vals[l]))));
  const flat = (t, letters) => t.f(letters.map(l => t.vals[l]));

  /* ---- All algebras on three elements ---- */
  const X = ['p', 'q', 'r'], S = [0, 1, 2];
  const subsets = [0, 1, 2, 3, 4, 5, 6, 7], elems = s => S.filter(i => s >> i & 1);
  const setName = s => (s ? `{${elems(s).map(i => X[i]).join(', ')}}` : '∅');
  // Each monad: the values of T X, η, the values of T (T X) with μ, and T σ. A value of T X is an index into tx.
  const MONADS = {
    option: {
      name: 'Option', tx: ['none', ...X.map(x => `some ${x}`)], eta: x => x + 1,
      ttx: [{ show: 'none', mu: 0, map: () => 0 }, { show: 'some none', mu: 0, map: s => s[0] + 1 }, ...S.map(x => ({ show: `some (some ${X[x]})`, mu: x + 1, map: s => s[x + 1] + 1 }))],
      say: s => `This is the set {p, q, r} with the <b>chosen element ${X[s[0]]}</b>, a pointed set.`, good: [1, 0, 1, 2], bad: [0, 1, 1, 2],
    },
    writer: {
      name: 'a note 0 or 1, notes added mod 2', tx: S.flatMap(x => [`(${X[x]}, 0)`, `(${X[x]}, 1)`]), eta: x => 2 * x,
      ttx: S.flatMap(x => [0, 1].flatMap(k => [0, 1].map(n => ({ show: `((${X[x]}, ${k}), ${n})`, mu: 2 * x + (n + k) % 2, map: s => 2 * s[2 * x + k] + n })))),
      say: s => { const m = S.filter(x => s[2 * x + 1] !== x); return `This is an <b>action</b>: note 0 does nothing, and note 1 ${m.length ? `swaps ${X[m[0]]} and ${X[m[1]]}` : 'does nothing either'}. Doing it twice is note 0 again.`; },
      good: [0, 1, 1, 0, 2, 2], bad: [0, 1, 1, 2, 2, 0],
    },
    sets: {
      name: 'finite sets', tx: subsets.map(setName), eta: x => 1 << x,
      ttx: Array.from({ length: 256 }, (_, F) => { const fam = subsets.filter(s => F >> s & 1); return { show: fam.length ? `{${fam.map(setName).join(', ')}}` : '∅', size: fam.length, mu: fam.reduce((a, b) => a | b, 0), map: s => fam.reduce((a, b) => a | 1 << s[b], 0) }; }).sort((a, b) => a.size - b.size),
      say: s => { const up = [...S].sort((a, b) => (a === b ? 0 : s[1 << a | 1 << b] === b ? -1 : 1)); return `This is a <b>join-semilattice with a least element</b>: the order ${up.map(i => X[i]).join(' ≤ ')}, and σ takes the greatest member. The empty set gives the least element of all, ${X[up[0]]}.`; },
      good: [0, 0, 1, 1, 2, 2, 2, 2], bad: [0, 0, 1, 2, 2, 0, 1, 0],
    },
  };
  const unitFailure = (m, s) => { const x = S.find(i => s[m.eta(i)] !== i); return x === undefined ? null : { input: m.tx[m.eta(x)], want: x, got: s[m.eta(x)] }; };
  const multFailure = (m, s) => { const t = m.ttx.find(t => s[t.mu] !== s[t.map(s)]); return t ? { input: t.show, flatTo: m.tx[t.mu], a: s[t.mu], insideTo: m.tx[t.map(s)], b: s[t.map(s)] } : null; };
  const lawful = m => {
    const out = [], n = m.tx.length;
    for (let c = 0; c < 3 ** n; c++) { const s = []; for (let i = 0, k = c; i < n; i++, k = Math.floor(k / 3)) s.push(k % 3); if (!unitFailure(m, s) && !multFailure(m, s)) out.push(s); }
    return out;
  };

  /* ---- What each law is needed for ---- */
  const EVALS = [
    { id: 'sum', name: 'sum', f: sum, unit: true, mult: true },
    { id: 'prod', name: 'product', f: xs => xs.reduce((a, b) => a * b, 1), unit: true, mult: true },
    { id: 'minus', name: 'subtract from the right', f: minus, unit: true, mult: false },
    { id: 'first', name: 'first, or 0', f: xs => xs[0] ?? 0, unit: true, mult: false },
    { id: 'zero', name: 'always 0', f: () => 0, unit: false, mult: true },
    { id: 'length', name: 'length', f: xs => xs.length, unit: false, mult: false },
  ];
  const NESTED = [[[5, 3], [1]], [[], [4]], [[2], [7]], [[6]]], PLAIN = [4, 1, 0], FREE = [[1, 2], [7], []];
  const show = x => (Array.isArray(x) ? `[${x.map(show).join(', ')}]` : String(x).replace('-', '−'));
  return { same, cut, value, inside, nameOf, TESTS, run, flat, X, MONADS, unitFailure, multFailure, lawful, EVALS, NESTED, PLAIN, FREE, show };
})();

(() => {
  if (!window.CatsUI) return;
  const L = window.CatsLogicIII4_2, { button, mount, verdict, register } = window.CatsUI;

  register('x4_2-cuts', root => {
    const ALL = ['x', 'y', 'z', 'w'];
    const PRE = { 'left unit': [1, [1, 0], [0, 0]], 'right unit': [1, [0, 1], [0, 0]], associativity: [3, [0, 0, 1, 0], [0, 1, 0, 0]], 'an empty list inside': [2, [0, 2, 0], [0, 1, 0]], 'four letters': [4, [0, 0, 1, 0, 0], [0, 1, 0, 0, 0]] };
    let n = 1, c = [[1, 0], [0, 0]], test = 'sum';
    mount(root, () => {
      const letters = ALL.slice(0, n), t = L.TESTS.find(x => x.id === test), parts = c.map(k => L.cut(letters, k)), ex = parts.map(L.inside), law = L.nameOf(...ex), v = parts.map(p => L.run(t, p)), v0 = L.flat(t, letters);
      const s = x => (typeof x === 'string' ? `“${x}”` : L.show(Math.round(x * 100) / 100));
      const row = i => `<div class="bar"><span>Cutting ${i + 1}:</span>${c[i].map((k, g) => `<button data-act="g:${i}:${g}" aria-label="Cutting ${i + 1}, ${g < n ? `before ${letters[g]}` : 'at the end'}: ${k} ${k === 1 ? 'cut' : 'cuts'}" style="min-width:2.4rem">${k ? '|'.repeat(k) : '·'}</button>${g < n ? `<b style="padding:0 .2rem">${letters[g]}</b>` : ''}`).join('')}</div>`;
      const wrong = [0, 1].filter(i => !L.same(v[i], v0));
      const say = ex[0] === ex[1] ? 'Both sides are the same expression, so this pair of cuttings says nothing. Move a cut.'
        : law ? `This is <b>${law}</b>.` : ex.some(e => e.includes('σ[')) ? 'A value on a list of three or more entries appears. The equation ties it to values on other lists. So such values cannot be chosen freely.' : 'A true equation in every monoid. It follows from the unit laws and associativity.';
      return `<h4>Cut one list in two ways</h4>
<p>Click between the letters to set no cut, one cut or two cuts. Two cuts side by side enclose an empty list. Both nested lists flatten to [${letters.join(', ')}], so by the second law they have the same value.</p>
<div class="bar">${Object.keys(PRE).map(k => button(k, L.same(PRE[k], [n, ...c]), `data-act="pre:${k}"`)).join('')}</div>
<div class="bar"><span>Letters:</span>${[1, 2, 3, 4].map(k => button(k, k === n, `data-act="n:${k}" aria-label="${k} ${k === 1 ? 'letter' : 'letters'}"`)).join('')}</div>
${row(0)}${row(1)}
<div aria-live="polite"><div class="table"><table><tr><th></th><th>nested list</th><th>evaluate inside first</th></tr>
${[0, 1].map(i => `<tr><td>Cutting ${i + 1}</td><td>${L.show(parts[i])}</td><td>${ex[i]}</td></tr>`).join('')}</table></div>
<p class="hot"><b>${ex[0]} &nbsp;=&nbsp; ${ex[1]}</b></p><p>${say}</p>
<p>Test it with a particular σ. All five obey the first law, σ[x] = x.</p>
<div class="bar">${L.TESTS.map(x => button(x.name, x.id === test, `data-act="t:${x.id}"`)).join('')}</div>
<p>With ${letters.map(l => `${l} = ${s(t.vals[l])}`).join(', ')}: flattened first <b>${s(v0)}</b>, cutting 1 <b>${s(v[0])}</b>, cutting 2 <b>${s(v[1])}</b>.</p>
<ul class="checks"><li>${wrong.length ? verdict(false, `The second law fails at cutting ${wrong.map(i => i + 1).join(' and at cutting ')}. So this σ is not an algebra of the list monad.`) : t.lawful ? verdict(true, 'All three agree, and they do for every list and every cutting: this σ obeys the second law.') : verdict(true, 'All three agree here, but <b>this σ does not obey the second law</b>. Find cuttings that show it.')}</li></ul></div>`;
    }, d => {
      const [a, ...r] = d.act.split(':');
      if (a === 'pre') { const p = PRE[r[0]]; n = p[0]; c = [[...p[1]], [...p[2]]]; }
      else if (a === 'n') { n = +r[0]; c = [Array(n + 1).fill(0), Array(n + 1).fill(0)]; c[0][n > 1 ? n - 1 : 0] = 1; }
      else if (a === 't') test = r[0];
      else { const [i, g] = r.map(Number); c[i][g] = (c[i][g] + 1) % 3; }
    });
  });

  register('x4_2-tables', root => {
    let id = 'option', s = [...L.MONADS.option.bad];
    const count = {};
    mount(root, () => {
      const m = L.MONADS[id], u = L.unitFailure(m, s), f = L.multFailure(m, s), k = count[id] ??= L.lawful(m).length, x = i => L.X[i];
      return `<h4>Build an algebra on {p, q, r}</h4>
<p>Choose a monad. Then click a value to change it. Every table is an algebra of the <em>functor</em>. Which ones are algebras of the <em>monad</em>?</p>
<div class="bar">${Object.entries(L.MONADS).map(([i, y]) => button(y.name, i === id, `data-act="m:${i}"`)).join('')}</div>
<div class="bar">${button('a lawful example', null, 'data-act="good"')}${button('an example that fails', null, 'data-act="bad"')}</div>
<div class="table"><table class="grid-table"><tr>${m.tx.map(y => `<th scope="col">${y}</th>`).join('')}</tr><tr>${m.tx.map((y, i) => `<td><button data-act="v:${i}" aria-label="σ of ${y} is ${x(s[i])}, change">${x(s[i])}</button></td>`).join('')}</tr></table></div>
<div aria-live="polite"><ul class="checks"><li>${u ? verdict(false, `<b>First law.</b> σ(${u.input}) must be ${x(u.want)}, but it is ${x(u.got)}.`) : verdict(true, '<b>First law.</b> Wrap an element, evaluate, and it is back.')}</li>
<li>${f ? verdict(false, `<b>Second law.</b> Take ${f.input}. Flatten first: ${f.flatTo}, with the value ${x(f.a)}. Evaluate inside first: ${f.insideTo}, with the value ${x(f.b)}.`) : verdict(true, `<b>Second law.</b> Both routes agree on all ${m.ttx.length} values with two layers.`)}</li></ul>
<p>${u || f ? 'So this is an algebra of the functor only.' : m.say(s)}</p>
<p>There are ${(3 ** m.tx.length).toLocaleString('en-GB')} tables, and ${k} of them obey both laws.</p></div>`;
    }, d => {
      const [a, v] = d.act.split(':');
      if (a === 'm') { id = v; s = [...L.MONADS[id].bad]; } else if (a === 'v') s[+v] = (s[+v] + 1) % 3; else s = [...L.MONADS[id][a]];
    });
  });

  register('x4_2-roles', root => {
    let id = 'minus', q = 'square', k = 0;
    const Q = { square: 'Is σ an arrow upstairs?', wrap: 'Triangle at U', free: 'Triangle at F' };
    mount(root, () => {
      const e = L.EVALS.find(x => x.id === id), s = L.show, xs = q === 'square' ? L.NESTED : q === 'wrap' ? L.PLAIN : L.FREE, x = xs[k], cell = (y, c = '') => `<td class="${c}">${s(y)}</td>`;
      let body, ok, general;
      if (q === 'square') {
        const fl = x.flat(), inn = x.map(e.f), a = e.f(fl), b = e.f(inn); ok = L.same(a, b); general = e.mult;
        body = `<div class="table"><table><tr><th></th><th>two layers</th><th>one layer</th><th>value</th></tr><tr><td>μ, then σ</td>${cell(x)}${cell(fl)}${cell(a, ok ? 'hot' : 'clash')}</tr><tr><td>T σ, then σ</td>${cell(x)}${cell(inn)}${cell(b, ok ? 'hot' : 'clash')}</tr></table></div>
<p>The first row evaluates in the free algebra (by joining), and then applies the arrow σ. The second row applies σ inside, and then evaluates in (ℤ, σ). For an arrow of algebras the two must agree. This is <b>the second law</b>, word for word.</p>`;
      } else if (q === 'wrap') {
        const v = e.f([x]); ok = v === x; general = e.unit;
        body = `<div class="table"><table><tr><th>start</th><th>η</th><th>U ε = σ</th></tr><tr>${cell(x)}${cell([x])}${cell(v, ok ? 'hot' : 'clash')}</tr></table></div><p>σ ∘ η must be the identity. This is <b>the first law of the algebra</b>.</p>`;
      } else {
        const w = x.map(y => [y]); ok = true; general = true;
        body = `<div class="table"><table><tr><th>start</th><th>F η = T η</th><th>ε at F a = μ</th></tr><tr>${cell(x)}${cell(w)}${cell(w.flat(), 'hot')}</tr></table></div><p>μ ∘ T η must be the identity. This is <b>a law of the monad</b>. The evaluator you chose does not occur in it: here ε is taken at the free algebra, and the evaluator of a free algebra is μ.</p>`;
      }
      const obj = e.unit && e.mult ? verdict(true, '(ℤ, σ) obeys both laws. It is an object of the category upstairs, and σ is the component of ε there.')
        : verdict(false, `(ℤ, σ) is not an object upstairs, so ε has no component there. ${e.unit ? 'σ ∘ η is the identity, but σ does not respect the evaluation. As a function it is fine. As an arrow of algebras it does not exist.' : e.mult ? 'σ respects the evaluation, but it does not give back a wrapped number.' : 'It fails both laws.'}`);
      return `<h4>What is each law needed for?</h4>
<p>Choose an evaluator σ for lists of whole numbers, and ask what the adjunction asks.</p>
<div class="bar">${L.EVALS.map(y => button(y.name, y.id === id, `data-act="e:${y.id}"`)).join('')}</div>
<div class="bar">${Object.entries(Q).map(([i, y]) => button(y, i === q, `data-act="q:${i}"`)).join('')}</div>
<div class="bar"><span>Value:</span>${xs.map((y, i) => button(s(y), i === k, `data-act="x:${i}"`)).join('')}</div>
<div aria-live="polite">${body}<ul class="checks"><li>${ok ? verdict(true, general ? 'Equal here, and for every value.' : 'Equal here, but <b>not for every value</b>. Try another one.') : verdict(false, 'Different. One such value is enough.')}</li><li>${obj}</li></ul></div>`;
    }, d => { const [a, v] = d.act.split(':'); if (a === 'e') id = v; else if (a === 'q') { q = v; k = 0; } else k = +v; });
  });
})();
