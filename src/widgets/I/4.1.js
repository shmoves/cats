// Lecture 4.1. CatsLogic4_1 is pure and tested in test/4.1.test.mjs; the rest draws it.
window.CatsLogic4_1 = (() => {
  const L = window.CatsLogic;
  // Every category here is { name, objects: [[name, x, y]], hom(X, Y) -> names of all arrows X -> Y, identity included }.
  const fromTable = c => {
    const C = L.category(c);
    return { ...c, hom: (X, Y) => C.arrows.filter(a => a.from === X && a.to === Y).map(a => a.name) };
  };
  const fromDivides = c => ({ ...c, hom: (X, Y) => (Y % X === 0 ? [X === Y ? 'id' + X : `${X} divides ${Y}`] : []) });
  // Functions between small sets. With partial = true an input may also have no answer.
  const fromSets = (c, sets, partial = false) => ({ ...c, hom: (X, Y) => {
    const A = sets[X], B = partial ? [...sets[Y], '–'] : sets[Y];
    return [...L.functions(A.length, B.length)].map(f => (A.length ? A.map((a, i) => `${a}↦${B[f[i]]}`).join(', ') : 'the empty function'));
  } });
  const opposite = C => ({ ...C, reversed: !C.reversed, hom: (X, Y) => C.hom(Y, X) });

  // dir 'in' tests terminal, dir 'out' tests initial.
  const test = (C, T, dir) => {
    const rows = C.objects.map(([X]) => ({ X, arrows: dir === 'in' ? C.hom(X, T) : C.hom(T, X) }));
    const none = rows.filter(r => r.arrows.length === 0).map(r => r.X), many = rows.filter(r => r.arrows.length > 1).map(r => r.X);
    return { rows, none, many, passes: !none.length && !many.length };
  };
  const winners = (C, dir) => C.objects.map(o => o[0]).filter(T => test(C, T, dir).passes);

  const setObjects = [['∅', 0, 0], ['{a}', 1.4, -.9], ['{*}', 1.4, .9], ['{0,1}', 2.8, 0]];
  const setContents = { '∅': [], '{a}': ['a'], '{*}': ['*'], '{0,1}': ['0', '1'] };
  const CATEGORIES = [
    fromSets({ name: 'Four sets, all functions', objects: setObjects,
      note: 'Two different objects pass the terminal test. Both have one element, but the test never mentions elements: it only counts arrows.' }, setContents),
    fromDivides({ name: 'Divisors of 12 (arrow = divides)', objects: [['1', 0, 0], ['2', 1, -1], ['3', 1, 1], ['4', 2.1, -1], ['6', 2.1, 1], ['12', 3.1, 0]],
      note: 'In an order there is never more than one arrow between two objects, so uniqueness cannot fail. Only existence is in question.' }),
    fromTable({ name: 'A fork with no top', objects: [['A', 0, 0], ['B', 1.6, -.7], ['C', 1.6, .7]], arrows: [['f', 'A', 'B'], ['g', 'A', 'C']], table: {},
      note: 'Nothing lies above B and nothing lies above C, but neither is above the other. So there is no terminal object.' }),
    fromTable({ name: 'Two tops', objects: [['A', 0, 0], ['B', 1.6, -.7], ['C', 1.6, .7]], arrows: [['f', 'A', 'B'], ['g', 'A', 'C'], ['s', 'B', 'C'], ['t', 'C', 'B']],
      table: { 's f': 'g', 't g': 'f', 't s': 'idB', 's t': 'idC' },
      note: 'B and C are both terminal. As the theorem below says, they are isomorphic, and s is the only arrow, so the only isomorphism, from B to C.' }),
    fromTable({ name: 'Two parallel arrows', objects: [['A', 0, 0], ['B', 1.8, 0]], arrows: [['f', 'A', 'B'], ['g', 'A', 'B']], table: {},
      note: 'B is reached from everywhere, but from A in two ways. Neither object is terminal or initial.' }),
    fromTable({ name: 'A spare loop', objects: [['A', 0, 0], ['T', 1.8, 0]], arrows: [['f', 'A', 'T'], ['e', 'T', 'T']], table: { 'e f': 'f', 'e e': 'e' },
      note: 'T has exactly one arrow from every other object, and still fails, because it has two arrows from itself. “Every object” includes T.' }),
    fromSets({ name: 'Partial functions', objects: setObjects,
      note: 'The same sets, with more arrows: a function may give no answer, written “–”. Now ∅ is terminal and initial at once, and the one-element sets are neither.' }, setContents, true),
  ];

  const isos = n => [...L.functions(n, n)].filter(f => new Set(f).size === n);
  const inverse = f => f.map((_, i) => f.indexOf(i));
  // Translate with p, translate back with the inverse of q: where does each element land?
  const roundTrip = (p, q) => L.compose(inverse(q), p);

  // A random path of functions from a set of size n to a set of size m, or null if there is none.
  const walk = (n, m, rng) => {
    if (n > 0 && m === 0) return null;
    const pick = k => Math.floor(rng() * k), sizes = [n];
    for (let i = pick(4); i > 0; i--) sizes.push(m === 0 ? 0 : 1 + pick(3));
    sizes.push(m);
    const steps = sizes.slice(1).map((s, i) => Array.from({ length: sizes[i] }, () => pick(s)));
    return { sizes, steps, composite: steps.reduce((f, g) => L.compose(g, f)) };
  };
  return { opposite, test, winners, CATEGORIES, fromTable, isos, inverse, roundTrip, walk };
})();

(() => {
  const L = window.CatsLogic4_1, { list, verdict, button, drawSets, mount, register } = window.CatsUI;
  const pick = (label, act, options, current) => `<div class="bar" role="group" aria-label="${label}"><span>${label}:</span>${options.map(([k, n]) => button(n, String(k) === String(current), `data-act="${act}:${k}"`)).join('')}</div>`;
  const plural = (n, w) => `${n} ${w}${n === 1 ? '' : 's'}`;
  let markers = 0;

  register('x4_1-hunt', root => {
    const U = 112, V = 92, marker = 'x41m' + markers++;
    let k = 0, reversed = false, dir = 'in', T = '{0,1}', all = false;
    const draw = mount(root, () => {
      const base = L.CATEGORIES[k], C = reversed ? L.opposite(base) : base, r = L.test(C, T, dir), word = dir === 'in' ? 'terminal' : 'initial';
      const pos = Object.fromEntries(C.objects.map(([n, x, y]) => [n, [x * U, y * V]]));
      const rad = 21;
      let s = '', top = '';
      for (const [X] of C.objects) for (const [Y] of C.objects) {
        const n = C.hom(X, Y).length, hot = dir === 'in' ? Y === T : X === T;
        if (!n || (X === Y && !hot)) continue;
        const [p, q] = [pos[X], pos[Y]], colour = hot ? (n > 1 ? 'bad' : 'b') : '';
        let d, lx, ly;
        if (X === Y) {
          const up = p[1] <= 0 ? -1 : 1;
          d = `M${p[0] - 9},${p[1] + up * 20} C${p[0] - 34},${p[1] + up * 62} ${p[0] + 34},${p[1] + up * 62} ${p[0] + 10},${p[1] + up * 23}`;
          [lx, ly] = [p[0] + 34, p[1] + up * 44];
        } else {
          const dx = q[0] - p[0], dy = q[1] - p[1], l = Math.hypot(dx, dy), nx = dy / l, ny = -dx / l, b = C.hom(Y, X).length ? 30 : 0;
          const cx = (p[0] + q[0]) / 2 + nx * b, cy = (p[1] + q[1]) / 2 + ny * b;
          const at = (o, g) => { const m = Math.hypot(cx - o[0], cy - o[1]); return `${(o[0] + (cx - o[0]) / m * g).toFixed(1)},${(o[1] + (cy - o[1]) / m * g).toFixed(1)}`; };
          d = `M${at(p, rad + 1)} Q${cx.toFixed(1)},${cy.toFixed(1)} ${at(q, rad + 4)}`;
          [lx, ly] = [(p[0] + q[0]) / 2 + nx * (b / 2 + 11), (p[1] + q[1]) / 2 + ny * (b / 2 + 11)];
        }
        const g = `<g class="map ${colour}"${hot ? '' : ' opacity=".3"'}><path d="${d}" marker-end="url(#${marker})"/>${hot && n > 1 ? `<text x="${lx.toFixed(1)}" y="${(ly + 5).toFixed(1)}">×${n}</text>` : ''}</g>`;
        if (hot) top += g; else s += g;
      }
      s += top;
      for (const [n, [x, y]] of Object.entries(pos)) s += `<g class="dot${n === T ? ' sel' : ''}" role="button" tabindex="0" aria-pressed="${n === T}" aria-label="test object ${n}" data-dot="${n}"><circle cx="${x}" cy="${y}" r="${rad}"/><text x="${x}" y="${y + 4.5}">${n}</text></g>`;
      const xs = Object.values(pos).map(p => p[0]), ys = Object.values(pos).map(p => p[1]), x0 = Math.min(...xs) - 60, w = Math.max(...xs) + 60 - x0, y0 = Math.min(...ys) - 64, h = Math.max(...ys) + 64 - y0;
      const svg = `<svg viewBox="${x0} ${y0} ${w} ${h}" style="max-width:${w * 1.15}px;margin:auto"><defs><marker id="${marker}" viewBox="0 0 10 10" refX="8" refY="5" markerWidth="8" markerHeight="8" markerUnits="userSpaceOnUse" orient="auto"><path d="M1,1 L9,5 L1,9" fill="none" stroke="context-stroke" stroke-width="1.5"/></marker></defs>${s}</svg>`;
      const names = a => (a.length ? (a.length > 4 ? [...a.slice(0, 4), '…'] : a).join('; ') : 'none');
      const table = `<div class="table"><table><tr><th>Object X</th><th>Arrows ${dir === 'in' ? `X → ${T}` : `${T} → X`}</th><th>How many</th></tr>${r.rows.map(q => `<tr><td>${q.X}${q.X === T ? ' (itself)' : ''}</td><td>${names(q.arrows)}</td><td class="${q.arrows.length === 1 ? '' : 'clash'}">${q.arrows.length}</td></tr>`).join('')}</table></div>`;
      const W = d => { const w = L.winners(C, d); return w.length ? list(w) : 'none'; };
      return `<h4>Is this object terminal? Is it initial?</h4>
<p>Click an object to test it. To pass, the last column of the table must say 1 in <em>every</em> row. In the picture, ×2 means two arrows.</p>
<div class="bar"><label>Category: <select>${L.CATEGORIES.map((c, i) => `<option value="${i}"${i === k ? ' selected' : ''}>${c.name}</option>`).join('')}</select></label>${button('Reverse all arrows', reversed, 'data-act="flip"')}</div>
${pick('Count arrows', 'dir', [['in', `into ${T} (terminal?)`], ['out', `out of ${T} (initial?)`]], dir)}
${svg}${table}
<ul class="checks" aria-live="polite">
<li>${verdict(!r.none.length, r.none.length ? `Existence fails: there is no arrow ${dir === 'in' ? 'from' : 'to'} ${list(r.none)}.` : 'Existence: at least one arrow for every X.')}</li>
<li>${verdict(!r.many.length, r.many.length ? `Uniqueness fails: there is more than one arrow ${dir === 'in' ? 'from' : 'to'} ${list(r.many.map(X => (X === T ? `${T} itself` : X)))}.` : 'Uniqueness: at most one arrow for every X.')}</li>
<li><b>${T} is ${r.passes ? '' : 'not '}${word}${reversed ? ' in the reversed category' : ''}.</b>${reversed ? ` In the original category this says: ${T} is ${r.passes ? '' : 'not '}${dir === 'in' ? 'initial' : 'terminal'}. Same arrows, read from the other end.` : ''}</li></ul>
<div class="bar">${button(all ? 'Hide the full result' : 'Test every object', null, 'data-act="all"')}</div>
${all ? `<p aria-live="polite">Terminal: <b>${W('in')}</b>. Initial: <b>${W('out')}</b>. ${reversed ? 'Switch the reversal off, and these two answers trade places.' : base.note}</p>` : ''}`;
    }, d => {
      if (d.dot) T = d.dot;
      else if (d.act === 'flip') reversed = !reversed;
      else if (d.act === 'all') all = !all;
      else if (d.act?.startsWith('dir:')) dir = d.act.slice(4);
      else return false;
    });
    root.addEventListener('change', e => { k = +e.target.value; T = L.CATEGORIES[k].objects.at(-1)[0]; reversed = all = false; draw(); root.querySelector('select').focus(); });
  });

  register('x4_1-translate', root => {
    const kinds = [
      ['no elements', [], []], ['one element', ['0'], ['1']],
      ['two elements', ['true', 'false'], ['black', 'white']], ['three elements', ['1', '2', '3'], ['a', 'b', 'c']],
    ];
    let n = 2, p = 0, q = 1;
    mount(root, () => {
      const [, A, B] = kinds[n], all = L.isos(n), f = all[p], g = all[q], trip = L.roundTrip(f, g), ok = trip.every((v, i) => v === i);
      const name = h => (n ? h.map((t, i) => `${A[i]}↦${B[t]}`).join(', ') : 'the empty function');
      const back = L.inverse(g);
      const arrows = [...f.map((t, i) => ({ from: [0, i], to: [1, t], cls: 'a', shift: -5 })), ...back.map((t, i) => ({ from: [1, i], to: [0, t], cls: 'c', shift: 5 }))];
      const message = n === 0 ? 'There is nothing to translate, and only one way of doing so. No misunderstanding is possible.'
        : n === 1 ? 'There is only one isomorphism, so sender and receiver use the same one without having agreed on anything.'
        : ok ? `Every message survives, because both sides happened to choose the same isomorphism. They had to agree on that: of the ${all.length * all.length} ways to choose φ and ψ, only ${all.length} work.`
        : `Broken: ${list(trip.flatMap((t, i) => (t === i ? [] : [`${A[i]} comes back as ${A[t]}`])))}. Both sides use a perfectly good isomorphism, but not the same one. “A ≅ B” does not say which to use.`;
      return `<h4>“They are isomorphic, so just translate”</h4>
<p>A and B both have the chosen property. The sender translates A → B with φ (orange). The receiver translates back with the inverse of ψ (green, dashed). They have not talked to each other.</p>
${pick('A and B have', 'n', kinds.map((c, i) => [i, c[0]]), n)}
${pick(`Sender’s φ, ${all.length} to choose from`, 'p', all.map((h, i) => [i, name(h)]), p)}
${pick('Receiver’s ψ', 'q', all.map((h, i) => [i, name(h)]), q)}
${n ? drawSets([{ name: 'A', items: A }, { name: 'B', items: B }], arrows, () => false, null) : '<p>(A and B are both empty, so there is nothing to draw.)</p>'}
<p aria-live="polite"><span class="${ok ? 'ok' : 'no'}">${ok ? '✓' : '✗'}</span> ${message}</p>`;
    }, d => {
      const [a, v] = (d.act ?? '').split(':');
      if (a === 'n') { n = +v; p = 0; q = L.isos(n).length > 1 ? 1 : 0; } else if (a === 'p') p = +v; else if (a === 'q') q = +v; else return false;
    });
  });

  register('x4_1-paths', root => {
    const sources = { 2: ['x₁', 'x₂'], 1: ['x'], 0: [] }, targets = { 1: ['()'], 2: ['true', 'false'], 0: [] };
    let n = 2, m = 2, last = null, seen = new Map(), walks = 0;
    const reset = () => { last = null; seen = new Map(); walks = 0; };
    const go = times => { for (let i = 0; i < times; i++) { last = L.walk(n, m, Math.random); const key = last.composite.join(); seen.set(key, (seen.get(key) ?? 0) + 1); walks++; } };
    mount(root, () => {
      const S = sources[n], T = targets[m], possible = n > 0 && m === 0 ? 0 : m ** n;
      const name = key => (n ? key.split(',').map((t, i) => `${S[i]}↦${T[t]}`).join(', ') : 'the empty function');
      let picture = '';
      if (last && n) {
        const cols = last.sizes.map((s, i) => ({ name: i === 0 ? 'X' : i === last.sizes.length - 1 ? 'T' : 'Y' + '₁₂₃'[i - 1], items: i === 0 ? S : i === last.sizes.length - 1 ? T : Array.from({ length: s }, () => '·') }));
        let at = new Set(S.keys());
        const arrows = [];
        last.steps.forEach((f, i) => { const next = new Set(); f.forEach((t, j) => { if (at.has(j)) next.add(t); arrows.push({ from: [i, j], to: [i + 1, t], cls: at.has(j) ? 'a' : '' }); }); at = next; });
        picture = drawSets(cols, arrows, () => false, null);
      }
      const text = possible === 0 ? 'There is no path at all. X has an element, and some step would have to send it into an empty set. Existence fails, so ∅ is not terminal.'
        : !walks ? 'Take a walk. All steps are composed into a single arrow X → T, and the table counts which arrow you got.'
        : n === 0 ? `Out of the empty set there is only one function to any target, so every path gives the same arrow${m === 2 ? ', even to Bool: “always true” and “always false” are the same function on ∅' : ''}. This is ∅ being initial.`
        : m === 1 ? `${plural(walks, 'walk')}, one arrow. The steps in between do not matter: there is only one arrow X → T to arrive at.`
        : seen.size === possible ? `You have found all ${possible} arrows X → T. The walks fall into ${possible} different classes, so which path you take matters.`
        : `Arrows found so far: ${seen.size} of ${possible}. Keep walking.`;
      return `<h4>Every path shrinks to one arrow. To the same one?</h4>
<p>A walk goes from X through random sets Y and ends in T. The orange arrows show where the elements of X travel.</p>
${pick('Start X', 'n', [[2, 'two elements'], [1, 'one element'], [0, 'empty']], n)}
${pick('End T', 'm', [[1, 'Unit'], [2, 'Bool'], [0, 'empty']], m)}
<div class="bar">${[[1, 'Take a walk'], [20, 'Take 20 walks']].map(([t, l]) => button(l, null, `data-act="go:${t}"${possible ? '' : ' disabled'}`)).join('')}</div>
${picture}
${walks ? `<div class="table"><table><tr><th>Composite X → T</th><th>Walks that shrink to it</th></tr>${[...seen].sort().map(([key, c]) => `<tr${key === last.composite.join() ? ' class="hot"' : ''}><td>${name(key)}${key === last.composite.join() ? ' (last walk)' : ''}</td><td>${c}</td></tr>`).join('')}</table></div>` : ''}
<p aria-live="polite">${text}</p>`;
    }, d => {
      const [a, v] = (d.act ?? '').split(':');
      if (a === 'go') go(+v); else if (a === 'n') { n = +v; reset(); } else if (a === 'm') { m = +v; reset(); } else return false;
    });
  });
})();
