// Lecture III 7.2. CatsLogic7_2 is pure and tested in test/III/7.2.test.mjs; the rest draws it.
window.CatsLogic7_2 = (() => {
  /* ---------- Gluing ---------- */
  // `items` are names, `pairs` are gluings. The result is the list of classes, in the order of the items.
  const classes = (items, pairs) => {
    const root = Object.fromEntries(items.map(x => [x, x]));
    const find = x => (root[x] === x ? x : find(root[x]));
    for (const [x, y] of pairs) root[find(y)] = find(x);
    return items.filter(x => find(x) === x).map(r => items.filter(x => find(x) === r));
  };

  /* ---------- Round trips ---------- */
  // Two towns, 0 = Ash and 1 = Birch. A ferry has a dock and a landing place.
  const TOWN = ['Ash', 'Birch'];
  const FERRIES = { red: [1, 0], blue: [1, 0], green: [0, 1], white: [0, 0], grey: [1, 1] };
  const reach = (road, x, y) => x === y || road === 'both' || (road === 'one' && x < y);
  // Between two towns there is at most one way along the road, so the ferry describes the journey.
  const journeys = (road, on, c, d) => on.filter(k => reach(road, c, FERRIES[k][0]) && reach(road, FERRIES[k][1], d));
  const route = (k, c, d) => [c !== FERRIES[k][0] ? 'road' : '', k, FERRIES[k][1] !== d ? 'road' : ''].filter(Boolean).join(' + ');
  const trips = (road, on) => {
    const at = [0, 1].map(t => journeys(road, on, t, t)), sum = at.flatMap((ks, t) => ks.map(k => `${TOWN[t]}: ${route(k, t, t)}`));
    const arrows = road === 'none' ? [] : road === 'one' ? [[0, 1]] : [[0, 1], [1, 0]];
    // For the arrow a → b and r in P(b, a): the road in front gives a round trip from a, the road behind one from b.
    const gluings = arrows.flatMap(([a, b]) => journeys(road, on, b, a).map(k => ({ a, b, k, from: route(k, b, a), left: `${TOWN[a]}: ${route(k, a, a)}`, right: `${TOWN[b]}: ${route(k, b, b)}` })));
    const end = at[0].flatMap(x => at[1].map(y => [x, y])).filter(([x, y]) => road === 'none' || x === y);
    return { at, sum, gluings, classes: classes(sum, gluings.map(g => [g.left, g.right])), end };
  };

  /* ---------- Handlers ---------- */
  // Two profunctors with four diagonal entries each. A handler gives every entry an answer 0, 1 or 2.
  const B = { id: [0, 1], not: [1, 0], 'to false': [0, 0], 'to true': [1, 1] };
  const after = (g, f) => Object.keys(B).find(n => B[n].join() === f_g(g, f).join());
  const f_g = (g, f) => B[f].map(i => B[g][i]);
  const ferry = trips('one', ['red', 'blue']);
  const SCENES = {
    ferries: {
      name: 'round trips by ferry', entries: ferry.sum, gluings: ferry.gluings.map(g => [g.left, g.right, `the ${g.k} ferry from Birch to Ash, with the road in front or behind`]),
      presets: { 'which ferry?': [1, 2, 1, 2], 'which town?': [0, 0, 1, 1], 'same answer for all': [1, 1, 1, 1] },
    },
    functions: {
      name: 'functions Bool → Bool', entries: Object.keys(B),
      gluings: Object.keys(B).flatMap(f => Object.keys(B).map(r => [after(r, f), after(f, r), `“${r}” after “${f}”, or “${f}” after “${r}”`])).filter(([x, y]) => x !== y)
        .filter(([x, y], i, all) => all.findIndex(q => [q[0], q[1]].sort().join() === [x, y].sort().join()) === i),
      presets: { 'how many fixed points?': [2, 0, 1, 1], 'value at true': [1, 0, 0, 1], 'how many different values?': [2, 2, 1, 1] },
    },
  };
  const clashes = (scene, values) => { const { entries, gluings } = SCENES[scene]; return gluings.filter(([x, y]) => values[entries.indexOf(x)] !== values[entries.indexOf(y)]); };
  const handlers = (n, answers = 3) => (n === 0 ? [[]] : handlers(n - 1, answers).flatMap(h => Array.from({ length: answers }, (_, i) => [...h, i])));
  const fitting = (scene, answers = 3) => handlers(4, answers).filter(h => !clashes(scene, h).length);
  const sceneClasses = scene => classes(SCENES[scene].entries, SCENES[scene].gluings);

  /* ---------- The calculation ---------- */
  const RULES = { cont: 'continuity', curry: 'currying', yo: 'contravariant Yoneda', embed: 'two objects with the same tests' };
  const CALC = [
    { line: '<b>Set</b>(∫<sup>x</sup> <b>C</b>(x, a) × F x, s)', what: 'a function h out of the coend', rule: 'cont',
      wrong: { curry: 'There is a product, but it stands inside the coend. Currying needs “Set(A × B, s)”, with the product directly on the left.', yo: 'This rule needs an integral with the letter below, and a hom-set as the first argument of a Set under it. Here the letter stands above.', embed: 'Not yet. One needs a second object whose functions into s are the same.' } },
    { line: '∫<sub>x</sub> <b>Set</b>(<b>C</b>(x, a) × F x, s)', what: 'one function for each x: (k, v) ↦ h(in<sub>x</sub>(k, v))', rule: 'curry',
      wrong: { cont: 'It has been used: the letter stands below now, and there is no coend left.', yo: 'Almost. The hom-set C(x, a) must be alone on the left. F x is still in the way.', embed: 'Not yet. This is still an integral, not Set(something, s).' } },
    { line: '∫<sub>x</sub> <b>Set</b>(<b>C</b>(x, a), <b>Set</b>(F x, s))', what: 'k ↦ (v ↦ h(in<sub>x</sub>(k, v)))', rule: 'yo',
      wrong: { cont: 'There is no coend in this line.', curry: 'It would lead back to the line before.', embed: 'Not yet. This is still an integral, not Set(something, s).' } },
    { line: '<b>Set</b>(F a, s)', what: 'v ↦ h(in<sub>a</sub>(id, v)): the entry at x = a, at the identity', rule: 'embed',
      wrong: { cont: 'There is no coend in this line.', curry: 'There is no product in this line.', yo: 'There is no integral left. The letter x has disappeared.' } },
    { line: '∫<sup>x</sup> <b>C</b>(x, a) × F x &nbsp;≅&nbsp; F a', what: 'Put s = the coend and h = id, and get v ↦ in<sub>a</sub>(id, v). Put s = F a on the last line and go up, and get (k, v) ↦ F k (v).' },
  ];

  /* ---------- Words with values ---------- */
  // A pair (word, values): the word uses the places 0 … n-1, and values[i] is what stands in place i.
  const list = ({ word, values }) => word.map(i => values[i]);
  // One gluing for g : {0..m-1} → {0..n-1}: (word, values after g) ~ (word renamed by g, values).
  const forward = (word, g, values) => [{ word, values: g.map(j => values[j]) }, { word: word.map(i => g[i]), values }];
  const MAX = 5;
  const moves = s => {
    const { word, values } = s, n = values.length, out = [];
    const same = values.findIndex((v, i) => values.indexOf(v) < i);
    if (same > 0) {   // merge place `same` into the earlier one with the same value
      const to = values.indexOf(values[same]), g = values.map((_, i) => (i === same ? to : i > same ? i - 1 : i));
      out.push({ id: 'merge', label: `merge x${to} and x${same}`, g, dir: 1, next: { word: word.map(i => g[i]), values: values.filter((_, i) => i !== same) } });
    }
    const idle = values.findIndex((_, i) => !word.includes(i));
    if (idle >= 0) {  // leave out a place that the word does not use
      const g = values.map((_, i) => i).filter(i => i !== idle);
      out.push({ id: 'drop', label: `drop x${idle}`, g, dir: -1, next: { word: word.map(i => g.indexOf(i)), values: g.map(i => values[i]) } });
    }
    if (n < MAX) {
      out.push({ id: 'add', label: `add an unused place`, g: values.map((_, i) => i), dir: 1, next: { word, values: [...values, 'c'] } });
      const pos = word.findIndex((i, p) => word.indexOf(i) < p);
      if (pos >= 0) out.push({ id: 'split', label: `split x${word[pos]}`, g: [...values.map((_, i) => i), word[pos]], dir: -1, next: { word: word.map((i, p) => (p === pos ? n : i)), values: [...values, values[word[pos]]] } });
    }
    if (n > 1) { const g = values.map((_, i) => (i === 0 ? 1 : i === 1 ? 0 : i)); out.push({ id: 'swap', label: 'swap x0 and x1', g, dir: 1, next: { word: word.map(i => g[i]), values: g.map(i => values[i]) } }); }
    return out;
  };
  const isNormal = s => s.word.length === s.values.length && s.word.every((i, p) => i === p);
  // The gluing that leads from the normal form to s in one step: place p goes to the p-th letter of the word.
  const normal = s => ({ word: s.word.map((_, p) => p), values: list(s) });
  const STARTS = {
    'x1 x0 x0': { word: [1, 0, 0], values: ['a', 'b'] },
    'x0 x1 x2': { word: [0, 1, 2], values: ['b', 'a', 'a'] },
    'x3 x1 x0': { word: [3, 1, 0], values: ['a', 'a', 'c', 'b'] },
    'x0 x1': { word: [0, 1], values: ['a', 'b'] },
    'empty word': { word: [], values: ['a'] },
  };

  return { classes, TOWN, FERRIES, trips, SCENES, clashes, handlers, fitting, sceneClasses, after, RULES, CALC, list, forward, moves, isNormal, normal, STARTS, MAX };
})();

(() => {
  if (!window.CatsUI) return;
  const { verdict, button, mount, register } = window.CatsUI, L = window.CatsLogic7_2;
  const plural = (n, one, many = one + 's') => `${n} ${n === 1 ? one : many}`;

  register('x7_2-glue', root => {
    let road = 'one', on = ['red', 'blue'], done = 0;
    const roads = { none: 'no road', one: 'Ash → Birch', both: 'both ways' };
    const box = c => `<li>${c.map(x => `<b>${x}</b>`).join(' &nbsp;=&nbsp; ')}</li>`;
    mount(root, () => {
      const T = L.trips(road, on), n = T.gluings.length, now = L.classes(T.sum, T.gluings.slice(0, done).map(g => [g.left, g.right])), last = T.gluings[done - 1];
      const step = !n ? (road === 'none' ? 'Without a road there are only identities, and an identity glues an entry to itself. The coend is the whole sum.' : 'No ferry starts in one town and lands in the other the right way round for this road, so nothing is glued.')
        : !done ? 'So far this is only the sum: every town brings its own round trips. Now glue.'
        : `Gluing ${done} of ${n}: take “${last.from}” from ${L.TOWN[last.b]} to ${L.TOWN[last.a]}, and the road from ${L.TOWN[last.a]} to ${L.TOWN[last.b]}. Road first: <b>${last.left}</b>. Road last: <b>${last.right}</b>. Count them as one.`;
      return `<h4>First the sum, then the glue</h4>
<p>Choose the road and the ferries. Red and blue go from Birch to Ash, green goes from Ash to Birch, white stays at Ash and grey stays at Birch (sightseeing).</p>
<div class="bar"><b>Road</b> ${Object.entries(roads).map(([k, t]) => button(t, k === road, `data-act="road:${k}"`)).join('')}</div>
<div class="bar"><b>Ferries</b> ${Object.keys(L.FERRIES).map(k => button(k, on.includes(k), `data-act="ferry:${k}"`)).join('')}</div>
<div class="bar">${button('Next gluing', null, `data-act="step"${done >= n ? ' disabled' : ''}`)}${button('Glue all', null, `data-act="all"${done >= n ? ' disabled' : ''}`)}${button('Only the sum', null, `data-act="reset"${done ? '' : ' disabled'}`)}</div>
<ul class="checks" aria-live="polite"><li>${step}</li>
<li><b>Sum:</b> ${T.at[0].length} + ${T.at[1].length} = ${T.sum.length}. <b>${done >= n ? 'Coend' : 'Pieces so far'}:</b> ${now.length}. For comparison, the <b>end</b> has ${plural(T.end.length, 'element')}.</li></ul>
${now.length ? `<ol>${now.map(box).join('')}</ol>` : '<p>There is no round trip at all, so the sum and the coend are empty.</p>'}`;
    }, e => {
      const [a, v] = (e.act ?? '').split(':');
      if (a === 'road') { road = v; done = 0; }
      else if (a === 'ferry') { on = Object.keys(L.FERRIES).filter(k => (k === v ? !on.includes(k) : on.includes(k))); done = 0; }
      else if (a === 'step') done++; else if (a === 'all') done = L.trips(road, on).gluings.length; else if (a === 'reset') done = 0; else return false;
    });
  });

  register('x7_2-handlers', root => {
    let scene = 'ferries', values = [0, 0, 1, 1];
    mount(root, () => {
      const S = L.SCENES[scene], bad = L.clashes(scene, values), cls = L.sceneClasses(scene), fit = L.fitting(scene).length;
      return `<h4>Which handlers fit?</h4>
<p>A handler gives an answer 0, 1 or 2 for every entry of the sum. Click an answer to change it. When is it a function on the coend?</p>
<div class="bar"><b>Entries</b> ${Object.entries(L.SCENES).map(([k, s]) => button(s.name, k === scene, `data-act="scene:${k}"`)).join('')}</div>
<div class="bar"><b>Handlers</b> ${Object.entries(S.presets).map(([k, v]) => button(k, v.join() === values.join(), `data-act="pre:${k}"`)).join('')}</div>
<div class="table"><table><tr><th scope="col">entry</th><th scope="col">answer</th></tr>${S.entries.map((x, i) => `<tr><th scope="row">${x}</th><td class="${bad.some(g => g[0] === x || g[1] === x) ? 'clash' : ''}">${button(values[i], null, `data-act="turn:${i}" aria-label="${x}: answer ${values[i]}, change it"`)}</td></tr>`).join('')}</table></div>
<ul class="checks" aria-live="polite">${S.gluings.map(([x, y, why]) => { const ok = !bad.some(g => g[0] === x && g[1] === y); return `<li>${verdict(ok, `<b>${x}</b> and <b>${y}</b> are glued (${why}). ${ok ? 'They get the same answer.' : 'They get different answers.'}`)}</li>`; }).join('')}
<li>${bad.length ? 'So this is a function on the sum, and <b>not</b> on the coend.' : `It fits every gluing. So it is a function on the coend: ${cls.map(c => `{${c.join(', ')}} ↦ ${values[S.entries.indexOf(c[0])]}`).join('; ')}.`}</li>
<li>Of 3<sup>4</sup> = 81 handlers, ${fit} fit. The coend has ${cls.length} elements, and 3<sup>${cls.length}</sup> = ${3 ** cls.length}.</li></ul>`;
    }, e => {
      const act = e.act ?? '', k = act.split(':')[0], v = act.slice(k.length + 1);
      if (k === 'scene') { scene = v; values = [...Object.values(L.SCENES[v].presets)[1]]; }
      else if (k === 'pre') values = [...L.SCENES[scene].presets[v]];
      else if (k === 'turn') values = values.map((x, i) => (i === +v ? (x + 1) % 3 : x)); else return false;
    });
  });

  register('x7_2-calc', root => {
    let at = 0, wrong = null;
    mount(root, () => {
      const end = at === L.CALC.length - 1;
      const rows = L.CALC.slice(0, at + 1).map((c, i) => `<tr><td>${i && i < L.CALC.length - 1 ? '≅ ' : i ? 'so ' : ''}${c.line}</td><td>${i ? L.RULES[L.CALC[i - 1].rule] : 'start: a test set s'}</td><td>${c.what}</td></tr>`).join('');
      return `<h4>Calculate it yourself</h4>
<p>Choose the rule for the next line. The last column follows one function h down the page.</p>
<div class="table"><table><tr><th scope="col">line</th><th scope="col">by</th><th scope="col">what h has become</th></tr>${rows}</table></div>
<div class="bar"><b>Next rule</b> ${Object.entries(L.RULES).map(([k, n]) => button(n, null, `data-act="use:${k}"${end ? ' disabled' : ''}`)).join('')}</div>
<div class="bar">${button('Start again', null, `data-act="reset"${at || wrong ? '' : ' disabled'}`)}</div>
<ul class="checks" aria-live="polite"><li>${end ? verdict(true, 'Done. The last step also needs that no line has looked at s: the correspondence is natural in s.') : wrong ? verdict(false, `${L.RULES[wrong][0].toUpperCase() + L.RULES[wrong].slice(1)}: ${L.CALC[at].wrong[wrong]}`) : 'Look at the outermost sign of the last line. Which rule fits its shape?'}</li></ul>`;
    }, e => {
      const [k, v] = (e.act ?? '').split(':');
      if (k === 'reset') { at = 0; wrong = null; }
      else if (k === 'use') { if (L.CALC[at].rule === v) { at++; wrong = null; } else wrong = v; } else return false;
    });
  });

  register('x7_2-words', root => {
    let name = 'x1 x0 x0', s = L.STARTS[name], count = 0, note = '';
    const word = w => (w.length ? w.map(i => `x${i}`).join(' ') : 'the empty word');
    mount(root, () => {
      const xs = L.list(s), ms = L.moves(s), nf = L.normal(s);
      return `<h4>Many descriptions, one list</h4>
<p>A word in n letters, and a table with n values. Every button is one gluing, or one gluing backwards. Can you change the list?</p>
<div class="bar"><b>Start with</b> ${Object.keys(L.STARTS).map(k => button(k, k === name, `data-act="start:${k}"`)).join('')}</div>
<div class="table"><table class="grid-table"><tr><th scope="row">place</th>${s.values.map((_, i) => `<th scope="col">x${i}</th>`).join('') || '<td>none</td>'}</tr><tr><th scope="row">value</th>${s.values.map(v => `<td>${v}</td>`).join('') || '<td>none</td>'}</tr></table></div>
<p><b>Word:</b> ${word(s.word)} &nbsp; <b>List:</b> [${xs.join(', ')}]</p>
<div class="bar"><b>Glue</b> ${ms.map(m => button(m.label, null, `data-act="move:${m.id}"`)).join('')}${button('normal form', null, `data-act="normal"${L.isNormal(s) ? ' disabled' : ''}`)}</div>
<ul class="checks" aria-live="polite"><li>${note || 'Nothing glued yet.'}</li>
<li>${verdict(L.isNormal(s), L.isNormal(s) ? 'This is the normal form: the word is x0 x1 x2 …, and the table of values <i>is</i> the list.' : `Not the normal form. That would be the word ${word(nf.word)} with the values ${nf.values.join(', ') || 'none'}.`)}</li>
<li>${plural(count, 'step')} so far. The list has not changed.</li></ul>`;
    }, e => {
      const act = e.act ?? '', k = act.split(':')[0], v = act.slice(k.length + 1);
      const table = g => (g.length ? g.map((j, i) => `${i} ↦ ${j}`).join(', ') : 'the empty function');
      if (k === 'start') { name = v; s = L.STARTS[v]; count = 0; note = ''; }
      else if (k === 'move') { const m = L.moves(s).find(q => q.id === v); if (!m) return false; s = m.next; count++; note = `Glued along g: ${table(m.g)}${m.dir < 0 ? ', read backwards' : ''}.`; }
      else if (k === 'normal') { note = `Glued along g: ${table(s.word)}, read backwards. One gluing is enough: place i goes to the letter in position i of the word.`; s = L.normal(s); count++; } else return false;
    });
  });
})();
