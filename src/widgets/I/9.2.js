// Interactive parts of lecture 9.2. CatsLogic9_2 is pure and tested in test/9.2.test.mjs.
window.CatsLogic9_2 = (() => {
  /* ----- Containers. A value is a number, an array (List), or { some: v } / { none: true } (Option) ----- */
  const isList = Array.isArray, some = v => ({ some: v }), none = { none: true };
  const map = (f, c) => (isList(c) ? c.map(f) : c.none ? none : some(f(c.some)));
  const items = c => (isList(c) ? c : c.none ? [] : [c.some]);
  const size = c => (typeof c === 'number' ? 1 : items(c).length);
  const show = (v, top = true) => (typeof v === 'number' ? String(v) : isList(v) ? `[${v.map(x => show(x)).join(', ')}]`
    : v.none ? 'none' : top ? `some ${show(v.some, false)}` : `(some ${show(v.some, false)})`);
  // `fair` transformations never look at what is in the container; `biggest` does.
  const NT = {
    first: { from: 'List', to: 'Option', fair: true, run: xs => (xs.length ? some(xs[0]) : none), says: 'the first entry, if any' },
    last: { from: 'List', to: 'Option', fair: true, run: xs => (xs.length ? some(xs.at(-1)) : none), says: 'the last entry, if any' },
    reverse: { from: 'List', to: 'List', fair: true, run: xs => [...xs].reverse(), says: 'the entries in reverse order' },
    tail: { from: 'List', to: 'List', fair: true, run: xs => xs.slice(1), says: 'everything except the first entry' },
    toList: { from: 'Option', to: 'List', fair: true, run: m => items(m), says: 'none ↦ [], some x ↦ [x]' },
    biggest: { from: 'List', to: 'Option', fair: false, run: xs => (xs.length ? some(xs.reduce((a, b) => (size(b) > size(a) ? b : a))) : none), says: 'the entry with the most things in it (the earliest one if there is a tie)' },
  };
  // The two routes round the square of β ⋆ α.
  function square(alpha, beta, v) {
    const a = NT[alpha].run, b = NT[beta].run;
    const inside = map(a, v), outside = b(v), one = b(inside), two = map(a, outside);
    return { inside, outside, one, two, same: show(one) === show(two), runsInsideFirst: size(v), runsOutsideFirst: size(outside) };
  }
  const INPUTS = [[[1, 2], [3, 4]], [[5], [1, 2, 3], [4, 6]], [[], [7, 8]], [[9]], []];

  /* ----- Interchange: two inner steps and two outer steps, in any order ----- */
  const CHAINS = [
    { name: 'first, toList / last, toList', inner: ['first', 'toList'], outer: ['last', 'toList'], input: [[1, 2], [3, 4]] },
    { name: 'reverse, first / tail, last', inner: ['reverse', 'first'], outer: ['tail', 'last'], input: [[1, 2], [3, 4], [5, 6]] },
    { name: 'tail, last / first, toList', inner: ['tail', 'last'], outer: ['first', 'toList'], input: [[1, 2, 3], [4]] },
  ];
  const PATHS = ['IIOO', 'OOII', 'IOIO', 'IOOI', 'OIIO', 'OIOI'];
  function walk(chain, path) {
    let v = chain.input, i = 0, o = 0;
    const trail = [{ i, o, v }];
    for (const s of path) {
      v = s === 'I' ? map(NT[chain.inner[i++]].run, v) : NT[chain.outer[o++]].run(v);
      trail.push({ i, o, v });
    }
    return trail;
  }
  const kinds = names => [NT[names[0]].from, NT[names[0]].to, NT[names[1]].to];
  // Which side of the interchange law a complete path computes: through the centre, or round it.
  const side = path => (path === 'IIOO' || path === 'OOII' ? 'left' : 'right');

  /* ----- Timetables: Ulm -> {Bonn, Mainz} -> {Linz, Graz} -> Wien ----- */
  const B = ['Bonn', 'Mainz'], C = ['Linz', 'Graz'];
  function journeys(t) {
    const left = [], right = [];
    for (let b = 0; b < 2; b++) for (let r = 1; r <= t.R[b]; r++) for (let c = 0; c < 2; c++)
      for (let s = 1; s <= t.S[b][c]; s++) for (let k = 1; k <= t.T[c]; k++) left.push({ b, r, c, s, k });
    for (let c = 0; c < 2; c++) for (let b = 0; b < 2; b++) for (let r = 1; r <= t.R[b]; r++)
      for (let s = 1; s <= t.S[b][c]; s++) for (let k = 1; k <= t.T[c]; k++) right.push({ b, r, c, s, k });
    return { left, right };
  }
  const leg = (n, i) => `${n}${i}`;
  const showLeft = j => `(${B[j.b]}, ${leg('r', j.r)}, (${C[j.c]}, ${leg('s', j.s)}, ${leg('t', j.k)}))`;
  const showRight = j => `(${C[j.c]}, (${B[j.b]}, ${leg('r', j.r)}, ${leg('s', j.s)}), ${leg('t', j.k)})`;
  // The same totals as matrix products, bracketed in two ways.
  const count = t => ({
    left: [0, 1].reduce((n, b) => n + t.R[b] * [0, 1].reduce((m, c) => m + t.S[b][c] * t.T[c], 0), 0),
    right: [0, 1].reduce((n, c) => n + [0, 1].reduce((m, b) => m + t.R[b] * t.S[b][c], 0) * t.T[c], 0),
  });

  return { NT, map, show, size, square, INPUTS, CHAINS, PATHS, walk, kinds, side, B, C, journeys, showLeft, showRight, count };
})();

(() => {
  if (!window.CatsUI) return;
  const L = window.CatsLogic9_2, { verdict, button, mount, register } = window.CatsUI;
  const code = v => `<code>${v}</code>`;
  const options = (pairs, now) => pairs.map(([v, t]) => `<option value="${v}"${String(v) === String(now) ? ' selected' : ''}>${t}</option>`).join('');
  const times = n => (n === 1 ? 'once' : n === 0 ? 'not at all' : `${n} times`);

  register('x9_2-square', root => {
    let alpha = 'first', beta = 'last', k = 0;
    const draw = mount(root, () => {
      const v = L.INPUTS[k], r = L.square(alpha, beta, v), fair = L.NT[beta].fair;
      const verdictText = r.same
        ? fair ? 'Both routes give the same value. They always will: this is the naturality square of β, taken at the arrow α.'
          : 'The routes agree for this input. But biggest is not natural, so nothing guarantees it. Try other rows or another α.'
        : 'The routes disagree. The function biggest looks inside the rows, and α has changed what is there. So biggest is not a natural transformation, and β ⋆ α has no definite meaning.';
      return `<h4>One square, two routes</h4>
<p>A list of rows. α works <b>inside</b>, on every row. β works <b>outside</b>, on the list of rows as a whole.</p>
<div class="bar"><label>α inside: <select data-act="alpha">${options(['first', 'last', 'reverse', 'tail'].map(n => [n, n]), alpha)}</select></label>
<label>β outside: <select data-act="beta">${options(['first', 'last', 'reverse', 'tail', 'biggest'].map(n => [n, n === 'biggest' ? 'biggest (not natural)' : n]), beta)}</select></label>
<label>Rows: <select data-act="rows">${options(L.INPUTS.map((x, i) => [i, L.show(x)]), k)}</select></label></div>
<div class="table"><table class="grid-table">
<tr><td>start<br>${code(L.show(v))}</td><td>α on every row<br>→</td><td>${code(L.show(r.inside))}</td></tr>
<tr><td>β<br>↓</td><td></td><td>β<br>↓</td></tr>
<tr><td>${code(L.show(r.outside))}</td><td>α on what is left<br>→</td><td class="${r.same ? 'hot' : 'clash'}">${r.same ? code(L.show(r.one)) : `right, then down: ${code(L.show(r.one))}<br>down, then right: ${code(L.show(r.two))}`}</td></tr></table></div>
<ul class="checks" aria-live="polite"><li>${verdict(r.same, verdictText)}</li>
<li><b>Work.</b> Inside first, α runs ${times(r.runsInsideFirst)}. Outside first, it runs ${times(r.runsOutsideFirst)}.</li></ul>
<p>α = ${alpha}: ${L.NT[alpha].says}. β = ${beta}: ${L.NT[beta].says}.</p>`;
    }, () => false);
    root.addEventListener('change', e => {
      const w = e.target.dataset.act, v = e.target.value;
      if (w === 'alpha') alpha = v; else if (w === 'beta') beta = v; else k = +v;
      draw();
    });
  });

  register('x9_2-interchange', root => {
    let c = 0, path = '', tried = new Map();
    const draw = mount(root, () => {
      const ch = L.CHAINS[c], trail = L.walk(ch, path), at = trail.at(-1), done = path.length === 4;
      if (done) tried.set(path, L.show(at.v));
      const G = L.kinds(ch.outer), F = L.kinds(ch.inner);
      const cell = (o, i) => {
        const s = trail.find(t => t.i === i && t.o === o), now = at.i === i && at.o === o;
        return `<td class="${now ? 'hot' : ''}"><small>${G[o]} (${F[i]} ℕ)</small><br>${s ? code(L.show(s.v)) : '·'}</td>`;
      };
      const row = o => `<tr>${[0, 1, 2].map(i => cell(o, i)).join('')}</tr>`;
      const names = path.split('').map((s, n) => (s === 'I' ? 'inner ' + (path.slice(0, n + 1).match(/I/g).length === 1 ? 'α' : 'α′') : 'outer ' + (path.slice(0, n + 1).match(/O/g).length === 1 ? 'β' : 'β′')));
      const same = new Set(tried.values()).size <= 1;
      const text = !path ? 'Nothing done yet. Take four steps, in any order you like.'
        : !done ? `So far: ${names.join(', then ')}.`
        : L.side(path) === 'left'
          ? `${names.join(', then ')}. You did both steps of one kind before the other kind, so you went round the rim. This computes (β′ · β) ⋆ (α′ · α), the left side of the law.`
          : `${names.join(', then ')}. You passed through the centre: one inner and one outer step, then again one of each. This computes (β′ ⋆ α′) · (β ⋆ α), the right side of the law.`;
      return `<h4>Four steps, six orders</h4>
<p>Moving right works on the rows (α, then α′). Moving down works on the list of rows (β, then β′).</p>
<div class="bar"><label>Transformations: <select data-act="chain">${options(L.CHAINS.map((x, i) => [i, `inner ${x.inner.join(', ')}; outer ${x.outer.join(', ')}`]), c)}</select></label></div>
<div class="bar"><button data-act="I"${at.i === 2 ? ' disabled' : ''}>→ inner: ${at.i === 2 ? 'done' : ch.inner[at.i]}</button><button data-act="O"${at.o === 2 ? ' disabled' : ''}>↓ outer: ${at.o === 2 ? 'done' : ch.outer[at.o]}</button>
<button data-act="undo"${path ? '' : ' disabled'}>Undo</button>${button('Start again', null, 'data-act="again"')}</div>
<div class="table"><table class="grid-table">${[0, 1, 2].map(row).join('')}</table></div>
<div aria-live="polite"><p>${text}</p>
<ul class="checks"><li>${tried.size ? verdict(same, `Orders tried: ${tried.size} of 6. ${same ? `Every one ended in ${code([...tried.values()][0])}.` : 'They ended in different values.'}`) : 'No order finished yet.'}</li></ul></div>`;
    }, d => {
      if (d.act === 'I' || d.act === 'O') { if (path.split(d.act).length < 3) path += d.act; }
      else if (d.act === 'undo') path = path.slice(0, -1);
      else if (d.act === 'again') path = '';
      else return false;
    });
    root.addEventListener('change', e => { c = +e.target.value; path = ''; tried = new Map(); draw(); });
  });

  register('x9_2-tables', root => {
    const t = { R: [1, 1], S: [[2, 0], [1, 1]], T: [1, 1] };
    let shift = false;
    const LIMIT = 8;
    mount(root, () => {
      const { left, right } = L.journeys(t), n = left.length, tot = L.count(t);
      const partner = i => (shift ? left[(i + 1) % n] : left[i]);
      const b = (key, v, from, to) => `<button data-act="${key}" aria-label="${from} to ${to}: ${v} connections, press to change">${from} → ${to}: <b>${v}</b></button>`;
      const honest = !shift || n < 2;
      return `<h4>Three ways to compare two bracketings</h4>
<p>Travel from Ulm to Wien with two stopovers. Press a leg to change its number of connections (0, 1 or 2).</p>
<div class="bar">R: ${L.B.map((x, i) => b(`R${i}`, t.R[i], 'Ulm', x)).join('')}</div>
<div class="bar">S: ${L.B.flatMap((x, i) => L.C.map((y, j) => b(`S${i}${j}`, t.S[i][j], x, y))).join('')}</div>
<div class="bar">T: ${L.C.map((x, i) => b(`T${i}`, t.T[i], x, 'Wien')).join('')}</div>
<ul class="checks" aria-live="polite">
<li>${verdict(true, `<b>Is there a journey?</b> Left bracketing: ${n ? 'yes' : 'no'}. Right bracketing: ${n ? 'yes' : 'no'}. <b>Equal.</b>`)}</li>
<li>${verdict(true, `<b>How many?</b> Left: ${tot.left}. Right: ${tot.right}. <b>Equal.</b>`)}</li>
<li>${n ? `${verdict(false, '<b>Which ones?</b> The two collections have different members, as the table shows. <b>Not equal</b>, only matched.')}` : verdict(true, '<b>Which ones?</b> None on either side: here the collections are both empty.')}</li></ul>
${n ? `<div class="bar">${button('Match by moving brackets', !shift, 'data-act="honest"')}${button('Match with the next one', shift, 'data-act="shift"')}</div>
<div class="table"><table><tr><th>In (T ∘ S) ∘ R</th><th></th><th>In T ∘ (S ∘ R)</th></tr>${left.slice(0, LIMIT).map((j, i) => `<tr><td>${code(L.showLeft(j))}</td><td>↔</td><td class="${honest ? '' : 'clash'}">${code(L.showRight(partner(i)))}</td></tr>`).join('')}</table></div>
${n > LIMIT ? `<p>And ${n - LIMIT} more.</p>` : ''}
<p aria-live="polite">${honest ? shift ? 'With a single journey there is only one matching.' : 'Each journey is matched with itself: same stopovers, same legs, other brackets. This matching is the associator.' : 'This is also a one-to-one matching. But it pairs each journey with a different one, so it is not the associator. “Isomorphic” would not tell the two matchings apart.'}</p>` : '<p>Give every stage at least one connection to see journeys.</p>'}`;
    }, d => {
      const a = d.act;
      if (a === 'honest') shift = false; else if (a === 'shift') shift = true;
      else if (a[0] === 'S') t.S[+a[1]][+a[2]] = (t.S[+a[1]][+a[2]] + 1) % 3;
      else t[a[0]][+a[1]] = (t[a[0]][+a[1]] + 1) % 3;
    });
  });
})();
