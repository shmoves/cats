// Interactive parts of lecture 3.2. CatsLogic3_2 is pure and tested in test/3.2.test.mjs.
window.CatsLogic3_2 = (() => {
  // Subsets of {1, 2, 3} are arrays of booleans.
  const inclusion = (S, T) => {
    const only1 = S.flatMap((s, i) => (s && !T[i] ? [i + 1] : [])), only2 = T.flatMap((t, i) => (t && !S[i] ? [i + 1] : []));
    const both = S.flatMap((s, i) => (s && T[i] ? [i + 1] : [])), neither = S.flatMap((s, i) => (!s && !T[i] ? [i + 1] : []));
    const kind = !only1.length && !only2.length ? 'equal' : !only1.length ? 'S in T' : !only2.length ? 'T in S' : both.length ? 'overlap' : 'disjoint';
    return { only1, only2, both, neither, kind };
  };

  // Logged functions: input -> [value, message].
  const FUNS = {
    isEven: { from: 'Nat', to: 'Bool', run: n => [n % 2 === 0, 'isEven '] },
    halve: { from: 'Nat', to: 'Nat', run: n => [Math.floor(n / 2), n % 2 ? 'halve(rounded) ' : 'halve '] },
    addOne: { from: 'Nat', to: 'Nat', run: n => [n + 1, 'addOne '] },
    negate: { from: 'Bool', to: 'Bool', run: b => [!b, 'not '] },
    toNat: { from: 'Bool', to: 'Nat', run: b => [b ? 1 : 0, 'toNat '] },
    'id on Nat': { from: 'Nat', to: 'Nat', run: n => [n, ''] },
    'id on Bool': { from: 'Bool', to: 'Bool', run: b => [b, ''] },
  };
  const INPUTS = { Nat: [0, 3, 4, 7], Bool: [true, false] };
  const trace = (f, g, x) => {
    const p1 = FUNS[f].run(x);
    if (FUNS[f].to !== FUNS[g].from) return { p1, p2: null, out: null };
    const p2 = FUNS[g].run(p1[0]);
    return { p1, p2, out: [p2[0], p1[1] + p2[1]] };
  };

  // Candidate log types: values to try and a way of combining two messages.
  const LOGS = [
    { name: 'String, joined end to end', sign: '++', op: (x, y) => x + y, pool: ['a', 'b', 'ab', ''], works: true,
      note: 'This is the log of the lecture. Joining strings is associative, and the empty string is a unit on both sides. These are facts about all strings, not only the four tried here.' },
    { name: 'String, joined with a comma', sign: '⋈', op: (x, y) => x + ',' + y, pool: ['a', 'b', 'ab', ''], works: false,
      note: 'Associative, because the commas land in the same places either way. But there is no unit: every combination adds a comma, so nothing you combine with x can give x back. An exercise below repairs this.' },
    { name: 'String, keep only the later one', sign: '▹', op: (x, y) => y, pool: ['a', 'b', 'ab', ''], works: false,
      note: 'Associative: the last message wins, however you bracket. Every e is a unit on the left, since e ▹ x = x. None is a unit on the right, since x ▹ e = e throws x away. One side is not enough.' },
    { name: 'Number, added (counting steps)', sign: '+', op: (x, y) => x + y, pool: [0, 1, 2, 5], works: true,
      note: 'Each function reports what it cost, and composition adds up the bill. 0 is the unit.' },
    { name: 'Natural number, maximum (peak memory)', sign: 'max', op: (x, y) => Math.max(x, y), pool: [0, 1, 2, 5], works: true,
      note: 'Each function reports its peak, and composition keeps the larger one. 0 is the unit, because no natural number is smaller. Compare with addition: the same type of log, a different way of composing, and so a different category.' },
    { name: 'Number, subtracted', sign: '−', op: (x, y) => x - y, pool: [0, 1, 2, 5], works: false,
      note: 'Not associative: (5 − 2) − 1 = 2, but 5 − (2 − 1) = 4. And 0 works only on the right: x − 0 = x, but 0 − x = −x.' },
    { name: 'Number, averaged', sign: 'avg', op: (x, y) => (x + y) / 2, pool: [0, 2, 4, 8], works: false,
      note: 'Not associative: an average of averages depends on the grouping. It also has no unit, since the average of e and x is x only when e = x. To log an average, log the sum and the count, and divide at the end.' },
    { name: 'Bool, “or” (did anyone touch the disk?)', sign: '||', op: (x, y) => x || y, pool: [true, false], works: true,
      note: 'One “yes” anywhere makes the total “yes”. The unit is false: “I did nothing”. Bool has only two values, so here the table really has checked every case.' },
  ];
  const study = ({ op, pool }) => {
    let clash = null;
    for (const x of pool) for (const y of pool) for (const z of pool) if (!clash && op(op(x, y), z) !== op(x, op(y, z))) clash = [x, y, z];
    const left = pool.filter(e => pool.every(x => op(e, x) === x)), right = pool.filter(e => pool.every(x => op(x, e) === x));
    return { clash, left, right, unit: left.find(e => right.includes(e)) ?? null, triples: pool.length ** 3 };
  };
  return { inclusion, FUNS, INPUTS, trace, LOGS, study };
})();

(() => {
  const { verdict, button, mount, register } = window.CatsUI, L = window.CatsLogic3_2;
  const set = xs => (xs.length ? `{${xs.join(', ')}}` : '∅');
  const defs = '<defs><marker id="mh32" viewBox="0 0 10 10" refX="8" refY="5" markerWidth="8" markerHeight="8" markerUnits="userSpaceOnUse" orient="auto"><path d="M1,1 L9,5 L1,9" fill="none" stroke="context-stroke" stroke-width="1.5"/></marker></defs>';
  const arrow = (d, cls = '') => `<g class="map ${cls}"><path d="${d}" marker-end="url(#mh32)"/></g>`;
  const label = (x, y, t, style = '') => `<text x="${x}" y="${y}" text-anchor="middle" style="font:14px var(--sans);fill:var(--ink);${style}">${t}</text>`;
  const select = (key, options, value) => `<select data-pick="${key}" style="max-width:100%">${options.map(([v, t]) => `<option value="${v}"${String(v) === String(value) ? ' selected' : ''}>${t}</option>`).join('')}</select>`;

  register('x3_2-inclusion', root => {
    let S, T, which;
    const presets = { 'Overlapping': [[1, 1, 0], [0, 1, 1]], 'One inside the other': [[0, 1, 0], [1, 1, 0]], 'Nothing in common': [[1, 0, 0], [0, 1, 1]], 'Equal': [[1, 0, 1], [1, 0, 1]] };
    const load = n => { which = n; [S, T] = presets[n].map(s => s.map(Boolean)); };
    load('Overlapping');
    mount(root, () => {
      const r = L.inclusion(S, T), inS = [...r.only1, ...r.both].sort(), inT = [...r.only2, ...r.both].sort(), union = [...r.only1, ...r.both, ...r.only2].sort();
      const dots = (xs, x, y = 85) => xs.map((n, i) => `<g class="dot"><circle cx="${x + (i - (xs.length - 1) / 2) * 32}" cy="${y}" r="14"/><text x="${x + (i - (xs.length - 1) / 2) * 32}" y="${y + 4.5}">${n}</text></g>`).join('');
      const venn = `<svg viewBox="0 0 400 200" role="img" aria-label="S is ${set(inS)}, T is ${set(inT)}">
<circle cx="150" cy="85" r="78" style="fill:var(--set);fill-opacity:.12;stroke:var(--set)"/><circle cx="250" cy="85" r="78" style="fill:var(--cat);fill-opacity:.12;stroke:var(--cat)"/>
${label(75, 22, 'S')}${label(325, 22, 'T')}${dots(r.only1, 121)}${r.both.length === 3 ? r.both.map((n, i) => dots([n], 200, 53 + i * 32)).join('') : dots(r.both, 200)}${dots(r.only2, 279)}${dots(r.neither, 200, 182)}</svg>`;
      const node = (x, y, t, u) => `${label(x, y, t, 'font-weight:600')}${label(x, y + 18, u, 'fill:var(--soft)')}`;
      const same = (a, b) => a.join() === b.join();
      const edge = (d, a, b) => arrow(d, same(a, b) ? 'c' : 'b');
      const diamond = `<svg viewBox="0 0 300 230" role="img" aria-label="S ∩ T ${set(r.both)} below S and T, which are below S ∪ T ${set(union)}">${defs}${node(150, 18, 'S ∪ T', set(union))}${node(55, 108, 'S', set(inS))}${node(245, 108, 'T', set(inT))}${node(150, 198, 'S ∩ T', set(r.both))}
${edge('M75,92 L122,46', inS, union)}${edge('M225,92 L178,46', inT, union)}${edge('M122,184 L75,134', r.both, inS)}${edge('M178,184 L225,134', r.both, inT)}</svg>`;
      const row = (name, X) => `<tr><th scope="row">${name}</th>${X.map((on, i) => `<td>${button(on ? '●' : '', on, `data-cell="${name},${i}" aria-label="${i + 1} in ${name}"`)}</td>`).join('')}</tr>`;
      const text = {
        equal: 'Each is contained in the other, so S and T are the same set. This is antisymmetry: arrows both ways only between equal sets. All four corners of the diamond are one and the same object.',
        'S in T': 'Exactly one arrow, from S to T. The diamond collapses: S ∩ T is S itself, and S ∪ T is T itself. (Dashed arrows are identities.)',
        'T in S': 'Exactly one arrow, from T to S. The diamond collapses: S ∩ T is T itself, and S ∪ T is S itself. (Dashed arrows are identities.)',
        overlap: 'No arrow either way, although the sets share elements. S and T are not comparable, so the order is not total. All four corners are different sets: this is the diamond from the lecture, with a at the top and d at the bottom.',
        disjoint: 'No arrow either way: S and T are not comparable, so the order is not total. The bottom corner is the empty set, which is a subset of every set.',
      }[r.kind];
      return `<h4>Two subsets of {1, 2, 3}</h4><p>Choose which elements belong to S and to T. Can you get arrows in both directions? In neither?</p>
<div class="bar">${Object.keys(presets).map(n => button(n, n === which, `data-act="load:${n}"`)).join('')}</div>
<div class="table"><table class="grid-table"><tr><th></th>${[1, 2, 3].map(i => `<th scope="col">${i}</th>`).join('')}</tr>${row('S', S)}${row('T', T)}</table></div>
<div class="cols" style="align-items:center">${venn}${diamond}</div>
<ul class="checks" aria-live="polite"><li>${verdict(!r.only1.length, r.only1.length ? `S ⊆ T: no, ${r.only1[0]} is in S but not in T.` : inS.length ? 'S ⊆ T: yes, every element of S is in T.' : 'S ⊆ T: yes. S is empty, so there is no element that could fail.')}</li>
<li>${verdict(!r.only2.length, r.only2.length ? `T ⊆ S: no, ${r.only2[0]} is in T but not in S.` : inT.length ? 'T ⊆ S: yes, every element of T is in S.' : 'T ⊆ S: yes. T is empty, so there is no element that could fail.')}</li></ul><p>${text}</p>`;
    }, d => {
      if (d.act) return load(d.act.slice(5));
      const [n, i] = d.cell.split(','), X = n === 'S' ? S : T;
      X[i] = !X[i]; which = null;
    });
  });

  register('x3_2-steps', root => {
    let f = 'isEven', g = 'negate', x = 3, step = 0;
    const F = L.FUNS, str = s => `"${s}"`, pair = p => `(${p[0]}, ${str(p[1])})`;
    const draw = mount(root, () => {
      const t = L.trace(f, g, x), fits = !!t.p2, B = F[f].to, last = fits ? 4 : 2;
      const line = (n, code) => `<span style="display:block;padding:0 .3rem;${n.includes(step) ? 'background:var(--cat-bg);box-shadow:inset 3px 0 var(--cat)' : ''}">${code}</span>`;
      const code = `<pre tabindex="0"><code>${line([0], 'fun x =>')}${line([1], '  let p1 := f x')}${line([2, 3], '  let p2 := g p1.1')}${line([4], '  (p2.1, p1.2 ++ p2.2)')}</code></pre>`;
      const text = [
        `The input is <code>x = ${x}</code>. Nothing has run yet.`,
        `<b>Call f.</b> <code>f ${x}</code> returns the pair <code>${pair(t.p1)}</code>: a value and f's own message.`,
        fits ? `<b>Open the pair.</b> <code>p1</code> has type <code>${B} × String</code>, but <code>g</code> wants a <code>${B}</code>. Ordinary composition would be stuck here. So only <code>p1.1 = ${t.p1[0]}</code> goes on to g. The message <code>p1.2 = ${str(t.p1[1])}</code> takes the lower road and waits.`
          : `<b>Stuck, and rightly so.</b> The value <code>p1.1 = ${t.p1[0]}</code> has type <code>${B}</code>, but <code>g</code> takes a <code>${F[g].from}</code>. As arrows of the new category, f ends at ${B} and g starts at ${F[g].from}. Arrows that do not meet have no composite, in this category or any other. Pick another f or g.`,
        fits && `<b>Call g.</b> <code>g ${t.p1[0]}</code> returns <code>${pair(t.p2)}</code>. Note that g never saw f's message.`,
        fits && `<b>Join the messages</b>, f's first: <code>${str(t.p1[1])} ++ ${str(t.p2[1])} = ${str(t.out[1])}</code>. The result is <code>${pair(t.out)}</code>. This is the only place where anything is appended, and neither f nor g knows about it.${f.startsWith('id') || g.startsWith('id') ? ' The identity contributed the empty message, so the result is just that of the other function.' : ''}`,
      ][step];
      const seen = (n, s) => (step >= n && s !== null ? s : '');
      const box = (px, name, on) => `<rect x="${px - 42}" y="32" width="84" height="42" rx="8" style="fill:${on ? 'var(--cat-bg)' : 'var(--bg)'};stroke:${on ? 'var(--cat)' : 'var(--line)'}"/>${label(px, 58, name, 'font-size:14px;font-weight:600')}`;
      const small = 'font:12.5px var(--mono);', dim = on => (on ? '' : 'opacity:.25');
      const svg = `<svg viewBox="0 0 400 168" style="max-width:540px;margin:auto" role="img" aria-label="The value goes through f, then g; the messages are joined below">${defs}
${label(18, 58, x)}${arrow('M36,53 L56,53', 'a')}${box(102, f, step === 1)}
<g style="${dim(step >= 2)}">${arrow('M148,53 L234,53', fits ? 'a' : 'bad')}</g>${label(190, 43, seen(1, t.p1[0]))}${box(280, g, step === 3)}
<g style="${dim(step >= 3)}">${arrow('M326,53 L358,53', 'a')}</g>${label(380, 58, seen(3, fits ? t.p2[0] : null))}
<g style="${dim(step >= 1)}">${arrow('M102,76 L102,108', 'b')}</g>${label(102, 127, seen(1, str(t.p1[1])), small)}
<g style="${dim(step >= 3)}">${arrow('M280,76 L280,108', 'b')}</g>${label(280, 127, seen(3, fits ? str(t.p2[1]) : null), small)}
${label(191, 127, fits ? '++' : '', `font-weight:700;${dim(step >= 4)}`)}${label(191, 158, fits && step >= 4 ? `joined: ${str(t.out[1])}` : '', small)}</svg>`;
      const names = Object.entries(F).map(([n, q]) => [n, `${n} : ${q.from} → ${q.to} × String`]);
      return `<h4>Compose two logged functions, one step at a time</h4><p>Orange is the value, blue is the log. Predict the result before you step through it.</p>
<div class="bar"><label>first f = ${select('f', names, f)}</label></div><div class="bar"><label>then g = ${select('g', names, g)}</label></div><div class="bar"><label>input x = ${select('x', L.INPUTS[F[f].from].map(v => [v, v]), x)}</label></div>
${code}${svg}<p aria-live="polite" style="min-height:5.5em">${text}</p>
<div class="bar"><button data-act="back" aria-disabled="${step === 0}"${step === 0 ? ' style="opacity:.5"' : ''}>Back</button>${button(step < last ? 'Next step' : 'Start again', null, 'data-act="next"')}<span>Step ${step} of ${last}</span></div>`;
    }, d => {
      const last = L.FUNS[f].to === L.FUNS[g].from ? 4 : 2;
      if (d.act === 'back') { if (!step) return false; step--; } else step = step < last ? step + 1 : 0;
    });
    root.addEventListener('change', e => {
      const k = e.target.dataset.pick, v = e.target.value;
      if (k === 'f') { if (F[v].from !== F[f].from) x = L.INPUTS[F[v].from][1]; f = v; }
      else if (k === 'g') g = v; else x = L.INPUTS[F[f].from].find(q => String(q) === v);
      step = 0; draw();
    });
  });

  register('x3_2-logs', root => {
    let k = 0, v = { x: 0, y: 1, z: 2, e: 3 };
    const show = q => (typeof q === 'string' ? `"${q}"` : String(q));
    const draw = mount(root, () => {
      const log = L.LOGS[k], { op, pool, sign } = log, s = L.study(log), [x, y, z, e] = ['x', 'y', 'z', 'e'].map(n => pool[v[n]]);
      const S = q => `<code>${show(q)}</code>`, j = (a, b) => `${a} ${sign} ${b}`;
      const l = op(op(x, y), z), r = op(x, op(y, z)), idF = op(e, x), Fid = op(x, e), ok = !s.clash && s.unit !== null;
      const pick = n => select(n, pool.map((p, i) => [i, show(p)]), v[n]);
      const why = !ok ? `So this does not give a category. What breaks: ${[s.clash && 'associativity', !s.left.length && 'the law f ∘ id = f (no unit on the left)', !s.right.length && 'the law id ∘ f = f (no unit on the right)'].filter(Boolean).join('; ')}.` : e === s.unit ? 'So this gives a category.' : `So this gives a category, but only if id logs ${S(s.unit)}. The e you chose is not the unit.`;
      return `<h4>Which logs make a category?</h4><p>Three composable functions f, g, h log the messages x, y, z. Choose how messages are combined, and what the identity should log.</p>
<div class="bar"><label style="max-width:100%">Log type: ${select('k', L.LOGS.map((q, i) => [i, q.name]), k)}</label></div>
<div class="bar"><label>f logs x = ${pick('x')}</label><label>g logs y = ${pick('y')}</label><label>h logs z = ${pick('z')}</label><label>id logs e = ${pick('e')}</label></div>
<div class="table"><table><tr><th>Composite</th><th>Its log</th><th>Result</th></tr>
<tr><td>h ∘ (g ∘ f)</td><td>${j(`(${j('x', 'y')})`, 'z')}</td><td class="${l === r ? '' : 'clash'}">${S(l)}</td></tr><tr><td>(h ∘ g) ∘ f</td><td>${j('x', `(${j('y', 'z')})`)}</td><td class="${l === r ? '' : 'clash'}">${S(r)}</td></tr>
<tr><td>f ∘ id</td><td>${j('e', 'x')}</td><td class="${idF === x ? '' : 'clash'}">${S(idF)}${idF === x ? '' : `, not ${S(x)}`}</td></tr><tr><td>id ∘ f</td><td>${j('x', 'e')}</td><td class="${Fid === x ? '' : 'clash'}">${S(Fid)}${Fid === x ? '' : `, not ${S(x)}`}</td></tr></table></div>
<p>That was one choice of messages. Trying all ${pool.length} values listed:</p>
<ul class="checks" aria-live="polite"><li>${verdict(!s.clash, s.clash ? `Associative: no. Try x = ${S(s.clash[0])}, y = ${S(s.clash[1])}, z = ${S(s.clash[2])}.` : `Associative: no counterexample among ${s.triples} triples.`)}</li>
<li>${verdict(s.unit !== null, s.unit !== null ? `Unit: ${S(s.unit)} works on both sides.` : s.left.length ? `Unit: none. ${s.left.length === pool.length ? 'Every value works' : s.left.map(S).join(', ') + ' works'} on the left, but none on the right.` : s.right.length ? `Unit: none. ${s.right.map(S).join(', ')} works on the right, but none on the left.` : 'Unit: none, not even on one side.')}</li></ul>
<p><b>${why}</b> ${log.note}</p>`;
    }, () => false);
    root.addEventListener('change', e => {
      const n = e.target.dataset.pick;
      if (n === 'k') { k = +e.target.value; const m = L.LOGS[k].pool.length; v = { x: 0, y: 1, z: Math.min(2, m - 1), e: m - 1 }; const u = L.study(L.LOGS[k]).unit; if (u !== null) v.e = L.LOGS[k].pool.indexOf(u); } else v[n] = +e.target.value;
      draw();
    });
  });

  register('x3_2-which', (root, items) => {
    const names = { old: 'In the old one (types and functions)', new: 'In the new one (logged functions)', both: 'In both', none: 'In neither' };
    let i = 0, answer = null, right = 0, done = false;
    mount(root, () => {
      if (done) return `<h4>Which category?</h4><p>You got ${right} of ${items.length}.</p><div class="bar">${button('Start again', null, 'data-act="next"')}</div>`;
      const q = items[i];
      return `<div class="quiz"><h4>Which category? (${i + 1} of ${items.length})</h4><p>In which category is this true?</p><blockquote>${q.text}</blockquote>
<div class="bar">${Object.entries(names).map(([k, n]) => button(n, answer === k, `data-act="say:${k}"${answer ? ' aria-disabled="true"' : ''}`)).join('')}</div>
<div aria-live="polite">${answer ? `<p>${answer === q.answer ? '<span class="ok">✓ Right.</span>' : `<span class="no">✗ ${names[q.answer]}.</span>`} ${q.why}</p>` : ''}</div>${answer ? `<div class="bar">${button(i + 1 < items.length ? 'Next' : 'See result', null, 'data-act="next"')}</div>` : ''}</div>`;
    }, d => {
      if (d.act === 'next') { if (done) { i = right = 0; done = false; } else if (++i === items.length) done = true; answer = null; }
      else { if (answer) return false; answer = d.act.slice(4); if (answer === items[i].answer) right++; }
    });
  });
})();
