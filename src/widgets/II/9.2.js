// Lecture II 9.2: lenses as coalgebras, the way to the van Laarhoven form, the map of part II. Pure logic first, tested in test/II/9.2.test.mjs.
window.CatsLogicII9_2 = (() => {
  const same = (x, y) => JSON.stringify(x) === JSON.stringify(y);

  /* ---- Six lamps: number = 3 * colour + brightness - 1. The part is the colour: 0 red, 1 blue ---- */
  const LAMPS = [0, 1, 2, 3, 4, 5], PARTS = [0, 1];
  const get = s => Math.floor(s / 3), bright = s => (s % 3) + 1, lamp = (c, b) => 3 * c + b - 1;
  const partName = a => ['red', 'blue'][a], lampName = s => `${partName(get(s))} ${bright(s)}`;
  const table = f => LAMPS.map(s => PARTS.map(a => f(s, a)));
  const PRESETS = [
    { id: 'keep', name: 'Keeps the brightness', set: table((s, a) => lamp(a, bright(s))) },
    { id: 'one', name: 'Starts again at 1', set: table((_, a) => lamp(a, 1)) },
    { id: 'none', name: 'Does nothing', set: table(s => s) },
    { id: 'more', name: 'Brighter at each change', set: table((s, a) => (a === get(s) ? s : lamp(a, Math.min(3, bright(s) + 1)))) },
    { id: 'turn', name: 'Bright turns into dim', set: table((s, a) => (a === get(s) ? s : lamp(a, 4 - bright(s)))) },
  ];
  // A store is { u: entries, p: position }. gamma(s) = (set s, get s).
  const gamma = (set, s) => ({ u: set[s], p: get(s) });
  const eps = w => w.u[w.p];
  const delta = w => ({ u: PARTS.map(a => ({ u: w.u, p: a })), p: w.p });
  const mapS = (f, w) => ({ u: w.u.map(f), p: w.p });
  /** Everything that happens at one lamp, for both laws. */
  const follow = (set, s) => {
    const w = gamma(set, s), one = delta(w), two = mapS(x => gamma(set, x), w);
    const cells = PARTS.map(a => ({ a, entries: PARTS.map(b => same(one.u[a].u[b], two.u[a].u[b])), position: one.u[a].p === two.u[a].p }));
    return { w, back: eps(w), law1: eps(w) === s, one, two, cells, outer: one.p === two.p, law2: same(one, two) };
  };
  /** At which lamps does each law fail? The three lens laws are checked by their own formulas. */
  const failures = set => {
    const at = p => LAMPS.filter(s => !p(s));
    return {
      law1: at(s => follow(set, s).law1), law2: at(s => follow(set, s).law2),
      getPut: at(s => set[s][get(s)] === s),
      putGet: at(s => PARTS.every(a => get(set[s][a]) === a)),
      putPut: at(s => PARTS.every(a => PARTS.every(b => set[set[s][a]][b] === set[s][b]))),
    };
  };

  /** All pairs get, set with n wholes and 2 parts: how many are F-coalgebras, and how many fit the comonad? */
  const count = n => {
    let fit = 0; const all = 2 ** n * n ** (2 * n);
    for (let g = 0; g < 2 ** n; g++) {
      const look = s => (g >> s) & 1;
      for (let code = 0; code < n ** (2 * n); code++) {
        const put = (s, a) => Math.floor(code / n ** (2 * s + a)) % n;
        let ok = true;
        for (let s = 0; s < n && ok; s++) {
          if (put(s, look(s)) !== s) { ok = false; break; }
          for (const a of [0, 1]) { const t = put(s, a); if (look(t) !== a || put(t, 0) !== put(s, 0) || put(t, 1) !== put(s, 1)) { ok = false; break; } }
        }
        if (ok) fit++;
      }
    }
    return { all, fit };
  };

  /* ---- One lens in five forms ---- */
  const LENSES = [
    { id: 'first', name: 'the first number of a pair', S: 'ℕ × ℕ', A: 'ℕ', wholes: [[3, 8], [7, 2]], get: s => s[0], set: s => a => [a, s[1]],
      table: s => `n ↦ (n, ${s[1]})`, u: s => s[0] + s[1], uName: 'the sum of the two', uTable: s => `n ↦ n + ${s[1]}` },
    { id: 'odd', name: 'is the number odd?', S: 'ℕ', A: 'Bool', wholes: [7, 4], get: s => s % 2 === 1, set: s => a => s - (s % 2) + (a ? 1 : 0),
      table: s => `false ↦ ${s - (s % 2)}, true ↦ ${s - (s % 2) + 1}`, u: s => 10 * s, uName: 'ten times the number', uTable: s => `false ↦ ${10 * (s - (s % 2))}, true ↦ ${10 * (s - (s % 2) + 1)}` },
  ];
  const showX = x => (Array.isArray(x) ? `(${x.join(', ')})` : String(x));
  const FUNCTORS = [
    { id: 'id', name: 'Id', on: X => X, map: f => x => f(x), show: x => showX(x), k: { first: n => 10 * n, odd: b => !b }, kName: { first: 'ten times the part', odd: 'the opposite' } },
    { id: 'option', name: 'Option', on: X => `Option ${X}`, map: f => x => (x === null ? null : { some: f(x.some) }), show: x => (x === null ? 'none' : `some ${showX(x.some)}`),
      k: { first: n => (n >= 5 ? { some: n - 5 } : null), odd: b => (b ? { some: false } : null) }, kName: { first: 'five less, if that is possible', odd: 'false, but only if it was true' } },
    { id: 'list', name: 'List', on: X => `List ${X}`, map: f => x => x.map(f), show: x => `[${x.map(showX).join(', ')}]`, k: { first: n => [n - 1, n + 1], odd: b => [b, !b] }, kName: { first: 'both neighbours', odd: 'it, and the opposite' } },
    { id: 'const', name: 'Const A', on: () => 'A', map: () => x => x, show: x => showX(x), k: { first: n => n, odd: b => b }, kName: { first: 'only report the part', odd: 'only report the part' } },
  ];
  const chain = (lid, i, fid) => {
    const l = LENSES.find(x => x.id === lid), F = FUNCTORS.find(x => x.id === fid), s = l.wholes[i], k = F.k[lid], a = l.get(s);
    const beta = (u, p) => F.map(u)(k(p));                               // transform F k
    return { l, F, s, a, ka: k(a), lifted: F.map(l.set(s))(k(a)),         // the formula of II 9.1
      viaTheta: beta(x => l.set(s)(x), a),                               // β ∘ θ at the store here(s)
      withU: beta(x => l.u(l.set(s)(x)), a) };                           // β ∘ θ at the store (u, s)
  };

  /* ---- The map of part II ---- */
  const NODES = [
    { id: 'lim', name: 'Limits', x: 0, y: 0, link: '1.2.html', where: 'II 1.2 to 3.1', text: 'The best cone over a pattern: terminal objects, products, equalisers and pullbacks are one idea, and reversing the arrows gives colimits.' },
    { id: 'rep', name: 'Representables', x: 1.05, y: 0, link: '4.1.html', where: 'II 4.1', text: 'A functor into sets is representable if its elements over x are, naturally, the arrows out of one fixed object.' },
    { id: 'yo', name: 'Yoneda', x: 2.1, y: 0, link: '4.2.html', where: 'II 4.2 and 5.1', text: 'A transformation out of a hom-functor is known from one element, its value at the identity. So an object is known, up to isomorphism, from its arrows.' },
    { id: 'adj', name: 'Adjunctions', x: 0.68, y: 1, link: '5.2.html', where: 'II 5.2 to 6.2', text: 'Two functors in opposite directions, such that the arrows Ld → c correspond, naturally, to the arrows d → Rc.' },
    { id: 'mon', name: 'Monads and comonads', x: 1.6, y: 1, link: '7.1.html', where: 'II 6.2, 7.1 and 7.2', text: 'The two round trips of an adjunction. A monad wraps and flattens, a comonad reads at a focus and duplicates.' },
    { id: 'alg', name: 'Algebras', x: 0, y: 2, link: '8.1.html', where: 'II 8.1 and 8.2', text: 'One arrow FA → A evaluates one layer. The initial algebra is a recursive type, and the arrow out of it is a fold. Turned round: coalgebras, machines that make a step.' },
    { id: 'lens', name: 'Lenses', x: 2.1, y: 2, link: '9.1.html', where: 'II 9.1 and 9.2', text: 'A part that can be read and replaced. The same thing is a coalgebra of the store comonad, and a function for all functors.' },
    { id: 'three', name: 'Part III', x: 1.05, y: 3, link: '../index.html#III', where: 'the next course', text: 'String diagrams, algebras of a monad, Lawvere theories, profunctors, ends and coends.' },
  ];
  const EDGES = [
    ['lim', 'rep', 'A limit of D is an object that represents the functor “cones over D with apex c” (II 2.1 and 2.2). It is the version with arrows into the object.'],
    ['rep', 'yo', 'A representation is a natural isomorphism out of a hom-functor. By the Yoneda lemma it is one element, the universal one (II 4.2).'],
    ['lim', 'adj', 'If all diagrams of a shape have limits, taking the limit is right adjoint to c ↦ Δc, the constant diagram (II 6.1). And right adjoints preserve limits.'],
    ['yo', 'adj', 'The right adjoint of L is unique up to isomorphism, because two candidates have the same arrows into them. For left adjoints, the arrows out agree (II 5.2).'],
    ['adj', 'mon', 'R after L is a monad (II 6.2), and L after R is a comonad (II 7.2).'],
    ['lim', 'alg', 'An initial algebra is an initial object, which is a colimit, in the category of algebras (II 8.1).'],
    ['adj', 'alg', 'Lists are the free monoid, a left adjoint (II 6.2), and each List E is an initial algebra (II 8.2). Two universal properties of one type.'],
    ['mon', 'lens', 'A lawful lens is a coalgebra that fits the store comonad (this chapter).'],
    ['alg', 'lens', 'The pair of get and set is a coalgebra of a functor (II 8.2). This gives the arrow. The comonad gives the laws.'],
    ['yo', 'lens', 'The van Laarhoven form comes from the Yoneda lemma and the embedding, in a category of functors (this chapter).'],
    ['mon', 'three', 'Which algebras fit a monad? They form the largest adjunction that gives this monad.'],
    ['alg', 'three', 'Algebras of a monad are algebras of its functor that satisfy two laws.'],
    ['lens', 'three', 'In this chapter we used the set of all transformations from a store to F. Such a set is an end, and an end is a kind of limit.'],
  ];
  const edgesOf = id => EDGES.filter(e => e[0] === id || e[1] === id).map(([a, b, text]) => ({ other: a === id ? b : a, text }));

  return { same, LAMPS, PARTS, PRESETS, get, bright, partName, lampName, gamma, eps, delta, mapS, follow, failures, count, LENSES, FUNCTORS, showX, chain, NODES, EDGES, edgesOf };
})();

(() => {
  if (!window.CatsUI) return;
  const L = window.CatsLogicII9_2, { button, mount, verdict, list, register } = window.CatsUI;
  const cell = (text, ok) => `<td class="${ok ? 'hot' : 'clash'}">${text}${ok ? '' : ' ✗'}</td>`;

  register('x9_2-laws', root => {
    let set = L.PRESETS[1].set.map(r => [...r]), s = 1, law = 1;
    mount(root, () => {
      const f = L.follow(set, s), fail = L.failures(set), preset = L.PRESETS.find(p => L.same(p.set, set));
      const store = w => `(red ↦ ${L.lampName(w.u[0])}, blue ↦ ${L.lampName(w.u[1])}; ${L.partName(w.p)})`;
      const lamps = xs => list(xs.map(L.lampName));
      const editor = `<div class="table"><table><caption>The arrow γ: s ↦ (set s, get s). Press a lamp to follow it, press an entry to change it.</caption>
        <tr><th>lamp s</th><th>set s red</th><th>set s blue</th><th>get s</th></tr>${L.LAMPS.map(x => `<tr><th>${button(L.lampName(x), x === s, `data-act="s:${x}" style="white-space:nowrap" aria-label="Follow the lamp ${L.lampName(x)}"`)}</th>${L.PARTS.map(a =>
          `<td>${button(L.lampName(set[x][a]), null, `data-act="e:${x}${a}" style="white-space:nowrap" aria-label="Setting ${L.lampName(x)} to ${L.partName(a)} gives ${L.lampName(set[x][a])}. Change."`)}</td>`).join('')}<td>${L.partName(L.get(x))}</td></tr>`).join('')}</table></div>`;
      const one = `<ol><li><b>γ</b> packs the lamp: ${store(f.w)}</li><li><b>ε</b> reads the entry at the position ${L.partName(f.w.p)}: <b>${L.lampName(f.back)}</b></li></ol>
        ${verdict(f.law1, f.law1 ? `The same lamp again. In lens words: set s (get s) = s holds here.` : `We started with ${L.lampName(s)} and got ${L.lampName(f.back)}. In lens words: writing back the colour that was read has changed the lamp. <b>GetPut</b> fails.`)}`;
      const row = (name, route, c, mark) => `<tr><th>${name}</th>${L.PARTS.map(b => cell(L.lampName(route.u[b]), mark ? c.entries[b] : true)).join('')}${cell(L.partName(route.p), mark ? c.position : true)}</tr>`;
      const notes = f.cells.flatMap(c => {
        const x = f.w.u[c.a], out = [];
        if (!c.position) out.push(`At the place ${L.partName(c.a)}, the <b>positions</b> differ. We put ${L.partName(c.a)}, and reading gives ${L.partName(L.get(x))}. <b>PutGet</b> fails.`);
        const b = c.entries.indexOf(false);
        if (b >= 0) out.push(`At the place ${L.partName(c.a)}, the <b>entries</b> at ${L.partName(b)} differ. Setting ${L.partName(b)} at once gives ${L.lampName(set[s][b])}. Setting ${L.partName(c.a)} first and then ${L.partName(b)} gives ${L.lampName(set[x][b])}. <b>PutPut</b> fails.`);
        return out;
      });
      const two = `<p>Both routes start with γ, and arrive at a table of stores with position ${L.partName(f.w.p)}. ${f.outer ? 'This outer position is the same on both routes, for every lens.' : ''}</p>
        <div class="table"><table class="grid-table"><tr><th>at the place</th><th>route</th><th>entry at red</th><th>entry at blue</th><th>position</th></tr>${f.cells.map(c =>
          ['δ: only move the position', 'W(γ): pack the entry again'].map((n, i) => row(`${L.partName(c.a)}</th><th>${n}`, (i ? f.two : f.one).u[c.a], c, i === 1)).join('')).join('')}</table></div>
        ${notes.length ? verdict(false, notes.join('<br>')) : verdict(true, 'All small stores agree, in their positions and in their entries.')}`;
      const bad = law === 1 ? fail.law1 : fail.law2, jump = bad.length && !bad.includes(s) ? `<div class="bar">${button(`Go to a lamp where law ${law} fails: ${L.lampName(bad[0])}`, null, `data-act="s:${bad[0]}"`)}</div>` : '';
      return `<div class="bar" role="group" aria-label="Setter">${L.PRESETS.map(p => button(p.name, preset === p, `data-act="p:${p.id}"`)).join('')}</div>
        <div class="cols"><div>${editor}</div><div>
        <div class="bar" role="group" aria-label="Law">${button('Law 1: ε ∘ γ = id', law === 1, 'data-act="law:1"')}${button('Law 2: δ ∘ γ = W(γ) ∘ γ', law === 2, 'data-act="law:2"')}</div>
        <div aria-live="polite"><p>Lamp <b>${L.lampName(s)}</b>.</p>${law === 1 ? one : two}${jump}</div></div></div>
        <div class="checks" aria-live="polite"><p><b>All six lamps together</b></p>
        <p>${verdict(!fail.law1.length, `Law 1 ${fail.law1.length ? `fails at ${lamps(fail.law1)}` : 'holds'}. GetPut ${fail.getPut.length ? 'fails' : 'holds'}.`)}</p>
        <p>${verdict(!fail.law2.length, `Law 2 ${fail.law2.length ? `fails at ${lamps(fail.law2)}` : 'holds'}. PutGet ${fail.putGet.length ? 'fails' : 'holds'}, PutPut ${fail.putPut.length ? 'fails' : 'holds'}.`)}</p>
        <p>${fail.law1.length || fail.law2.length ? 'γ is a coalgebra of the functor, as every pair is, but it does not fit the comonad. The lens is not lawful.' : 'γ fits the comonad: this is a lawful lens.'}</p></div>`;
    }, d => {
      const [k, v] = (d.act ?? '').split(':');
      if (k === 'p') set = L.PRESETS.find(p => p.id === v).set.map(r => [...r]);
      else if (k === 's') s = +v;
      else if (k === 'e') { set[+v[0]][+v[1]] = (set[+v[0]][+v[1]] + 1) % 6; s = +v[0]; }
      else if (k === 'law') law = +v;
      else return false;
    });
  });

  register('x9_2-chain', root => {
    let lid = 'first', w = 0, fid = 'list', step = 0;
    mount(root, () => {
      const c = L.chain(lid, w, fid), { l, F, s } = c, x = L.showX(s), K = `“${F.kName[lid]}”`;
      const STEPS = [
        { type: `(S → A) × (S → A → S)`, now: `Two functions. At ${x}: the part is <b>${c.a}</b>, and set is <b>${l.table(s)}</b>.`, how: 'The start.' },
        { type: `S → Store A S`, now: `One function. ${x} ↦ <b>(${l.table(s)}; ${c.a})</b>`, how: 'Two functions out of S are one function into a product (I 4.2). Way back: the two projections.' },
        { type: `Store S ⇒ Store A`, now: `One transformation θ. It takes <i>any</i> table u on wholes. Example: u is ${l.uName}. Then (u; ${x}) ↦ <b>(${l.uTable(s)}; ${c.a})</b>.`, how: 'Currying (II 6.1) and the Yoneda lemma (II 4.2), for the functor Store A. Way back: ask with the identity as table.' },
        { type: `for every F: (Store A ⇒ F) → (Store S ⇒ F)`, now: `“Do θ first.” Take F = ${F.name} and the transformation β that belongs to the handler k = ${K}. With the same table u as in form 3 (${l.uName}), β ∘ θ sends (u; ${x}) to <b>${F.show(c.withU)}</b>.`, how: 'The embedding with arrows out (II 5.1), for a category whose objects are functors. Way back: ask with F = Store A and the identity transformation.' },
        { type: `for every F: (A → F A) → (S → F S)`, now: `The van Laarhoven form. With k = ${K}: k(${c.a}) = ${F.show(c.ka)}, and the result at ${x} is <b>${F.show(c.lifted)}</b>.`, how: 'Currying and the Yoneda lemma again, twice: once for the wholes and once for the parts, and for every F.' },
      ];
      const t = STEPS[step];
      return `<div class="bar" role="group" aria-label="Lens">${L.LENSES.map(y => button(y.name, y.id === lid, `data-act="l:${y.id}"`)).join('')}</div>
        <div class="bar" role="group" aria-label="Whole"><span>Whole s:</span>${l.wholes.map((y, i) => button(L.showX(y), i === w, `data-act="w:${i}"`)).join('')}</div>
        <div class="bar" role="group" aria-label="Functor"><span>Functor F (used from form 4 on):</span>${L.FUNCTORS.map(y => button(y.name, y.id === fid, `data-act="f:${y.id}"`)).join('')}</div>
        <div class="bar" role="group" aria-label="Form">${STEPS.map((_, i) => button(`Form ${i + 1}`, i === step, `data-act="g:${i}"`)).join('')}</div>
        <div aria-live="polite"><p><b>${t.type}</b><br>Here S = ${l.S} and A = ${l.A}.</p><p>${t.now}</p><p>${step ? '<b>What was used:</b> ' : ''}${t.how}</p>
        ${step === 4 && fid === 'const' ? '<p>Const A has no room for a whole, so only the part is left: this is <b>get</b>.</p>' : ''}${step === 4 && fid === 'option' && c.ka === null ? '<p>The handler refused the part, so there is no new whole either.</p>' : ''}</div>
        <div class="bar">${step ? button('← one step back', null, 'data-act="g:' + (step - 1) + '"') : ''}${step < 4 ? button('next form →', null, 'data-act="g:' + (step + 1) + '"') : ''}</div>`;
    }, d => {
      const [k, v] = (d.act ?? '').split(':');
      if (k === 'l') lid = v; else if (k === 'w') w = +v; else if (k === 'f') fid = v; else if (k === 'g') step = +v; else return false;
    });
  });

  register('x9_2-map', root => {
    let at = 'lens';
    const px = n => 85 + n.x * 190, py = n => 34 + n.y * 78, by = id => L.NODES.find(n => n.id === id), W = 140, H = 40;
    mount(root, () => {
      const n = by(at), es = L.edgesOf(at), near = id => es.some(e => e.other === id);
      const lines = L.EDGES.map(([a, b]) => {
        const p = by(a), q = by(b), on = a === at || b === at;
        return `<line x1="${px(p)}" y1="${py(p)}" x2="${px(q)}" y2="${py(q)}" stroke="var(${on ? '--cat' : '--line'})" stroke-width="${on ? 2.5 : 1.5}"${b === 'three' ? ' stroke-dasharray="5 4"' : ''}/>`;
      }).join('');
      const boxes = L.NODES.map(m => `<g role="button" tabindex="0" data-act="n:${m.id}" aria-pressed="${m.id === at}" aria-label="${m.name}, ${m.where}" style="cursor:pointer">
        <rect x="${px(m) - W / 2}" y="${py(m) - H / 2}" width="${W}" height="${H}" rx="8" fill="var(${m.id === at ? '--cat-bg' : '--panel'})" stroke="var(${m.id === at || near(m.id) ? '--cat' : '--line'})" stroke-width="${m.id === at ? 2.5 : 1.5}"/>
        <text x="${px(m)}" y="${py(m) + 5}" text-anchor="middle" style="font-size:${m.name.length > 14 ? 12 : 16}px;fill:var(--ink)">${m.name}</text></g>`).join('');
      return `<svg class="map" viewBox="0 0 570 292" role="group" aria-label="The topics of part II and their connections" style="width:100%;max-width:620px;display:block;margin:auto">${lines}${boxes}</svg>
        <div aria-live="polite"><p><b>${n.name}</b> (<a href="${n.link}">${n.where}</a>). ${n.text}</p><ul>${es.map(e => `<li><b>${by(e.other).name}</b>: ${e.text}</li>`).join('')}</ul></div>`;
    }, d => { const [k, v] = (d.act ?? '').split(':'); if (k !== 'n') return false; at = v; });
  });
})();
