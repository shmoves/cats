// Lecture II 6.1. CatsLogic6_1 is pure and tested in test/II/6.1.test.mjs; the rest draws it.
window.CatsLogic6_1 = (() => {
  /* ---------- Translations: three adjunctions between finite sets ---------- */
  // Finite functions are arrays of indices. A function space element is an array too.
  const range = n => [...Array(n).keys()];
  const NAMES = {
    product: { c: ['Ana', 'Ben', 'Cem'], a: ['red', 'blue'], b: ['S', 'M', 'L'] },
    sum: { a: ['red', 'blue'], b: ['S', 'M', 'L'], c: ['yes', 'no', 'maybe'] },
    curry: { z: ['Ana', 'Ben'], a: ['Mon', 'Tue'], b: ['home', 'office', 'off'] },
  };
  // unit and counit act on elements; mapL and mapR are what the functors do to a function.
  // product: f = { p, q } : (c, c) → (a, b),  g : c → a × b, a list of pairs.
  // sum:     f : a + b → c, a function on tagged values [tag, i],  g = { p, q } : (a, b) → (c, c).
  // curry:   f : z × a → b,  g : z → (a → b), a list of lists.
  const ADJ = {
    product: {
      unit: x => [x, x], mapR: f => ([x, y]) => [f.p[x], f.q[y]],
      counit: [([x]) => x, ([, y]) => y],
      toRight: f => f.p.map((_, x) => ADJ.product.mapR(f)(ADJ.product.unit(x))),
      toLeft: g => ({ p: g.map(ADJ.product.counit[0]), q: g.map(ADJ.product.counit[1]) }),
      count: n => [(n.a * n.b) ** n.c, n.a ** n.c * n.b ** n.c],
    },
    sum: {
      unit: [i => [0, i], j => [1, j]], mapL: g => ([t, i]) => [t, (t ? g.q : g.p)[i]], counit: ([, v]) => v,
      toRight: f => ({ p: f[0].map((_, i) => at(f, ADJ.sum.unit[0](i))), q: f[1].map((_, j) => at(f, ADJ.sum.unit[1](j))) }),
      toLeft: g => [g.p.map((_, i) => ADJ.sum.counit(ADJ.sum.mapL(g)([0, i]))), g.q.map((_, j) => ADJ.sum.counit(ADJ.sum.mapL(g)([1, j])))],
      count: n => [n.c ** (n.a + n.b), n.c ** n.a * n.c ** n.b],
    },
    curry: {
      unit: (z, nA) => range(nA).map(a => [z, a]), mapR: f => u => u.map(s => at(f, s)),
      mapL: g => ([z, a]) => [g[z], a], counit: ([u, a]) => u[a],
      toRight: f => f.map((row, z) => ADJ.curry.mapR(f)(ADJ.curry.unit(z, row.length))),
      toLeft: g => g.map((u, z) => u.map((_, a) => ADJ.curry.counit(ADJ.curry.mapL(g)([z, a])))),
      count: n => [n.b ** (n.z * n.a), (n.b ** n.a) ** n.z],
    },
  };
  const at = (f, [i, j]) => f[i][j];

  /* ---------- Adjoints between small orders ---------- */
  const line = n => ({ names: range(n).map(String), le: (a, b) => a <= b });
  const square = { names: ['∅', '{a}', '{b}', '{a,b}'], le: (a, b) => (a & b) === a };
  const PRESETS = {
    'A line': [line(5), line(5), [0, 1, 1, 3, 3]],
    'Size of a subset': [square, line(3), [0, 1, 1, 2]],
    'Between subsets': [square, square, [0, 1, 1, 1]],
  };
  const all = P => range(P.names.length);
  const flip = P => ({ names: P.names, le: (a, b) => P.le(b, a) });
  const greatest = (P, set) => set.find(m => set.every(x => P.le(x, m))) ?? null;
  const join = (P, set) => greatest(flip(P), all(P).filter(u => set.every(x => P.le(x, u))));
  const brokenMono = (P, Q, f) => { for (const a of all(P)) for (const b of all(P)) if (P.le(a, b) && !Q.le(f[a], f[b])) return [a, b]; return null; };
  // For each q: the elements p with f p ≤ q, and the greatest of them if there is one.
  const rightAdjoint = (P, Q, f) => all(Q).map(q => { const set = all(P).filter(p => Q.le(f[p], q)); return { set, best: greatest(P, set) }; });
  const leftAdjoint = (P, Q, f) => rightAdjoint(flip(P), flip(Q), f);
  // A join (of nothing, or of two elements) that f does not respect.
  const brokenJoin = (P, Q, f) => {
    if (f[join(P, [])] !== join(Q, [])) return [];
    for (const a of all(P)) for (const b of all(P)) if (a < b && f[join(P, [a, b])] !== join(Q, [f[a], f[b]])) return [a, b];
    return null;
  };

  /* ---------- Image, preimage, and the image with "all" ---------- */
  const PEOPLE = ['Ana', 'Ben', 'Cem', 'Dia', 'Eli'], CITIES = ['Oslo', 'Graz', 'Linz', 'Rome'];
  // Subsets are arrays of booleans.
  const some = (f, S, n) => range(n).map(y => f.some((v, x) => v === y && S[x]));
  const every = (f, S, n) => range(n).map(y => f.every((v, x) => v !== y || S[x]));
  const pre = (f, T) => f.map(y => T[y]);
  const inside = (S, T) => S.every((v, i) => !v || T[i]);
  const escapes = (S, T) => S.flatMap((v, i) => (v && !T[i] ? [i] : []));
  const subsets = n => range(2 ** n).map(k => range(n).map(i => !!(k >> i & 1)));
  const agree = (f, n) => {
    let pairs = 0, good = 0;
    for (const S of subsets(f.length)) for (const T of subsets(n)) {
      pairs++;
      if (inside(some(f, S, n), T) === inside(S, pre(f, T)) && inside(pre(f, T), S) === inside(T, every(f, S, n))) good++;
    }
    return { pairs, good };
  };

  /* ---------- Sizes that an adjoint must respect ---------- */
  // null stands for "infinitely many".
  const FUNCTORS = {
    '– × A': (x, a) => x * a,
    '(–)^A': (x, a) => x ** a,
    '– + A': (x, a) => x + a,
    'List': x => (x === 0 ? 1 : null),
  };
  const plus = (p, q) => (p === null || q === null ? null : p + q);
  const mult = (p, q) => (p === 0 || q === 0 ? 0 : p === null || q === null ? null : p * q);
  const sizes = (name, a, x, y) => {
    const F = n => FUNCTORS[name](n, a);
    return { zero: [F(0), 0], sum: [F(x + y), plus(F(x), F(y))], one: [F(1), 1], prod: [F(x * y), mult(F(x), F(y))] };
  };
  // Over all sizes up to 4: does the functor respect sums (as a left adjoint must), or products?
  const respects = (name, a) => {
    const ok = k => range(5).every(x => range(5).every(y => { const s = sizes(name, a, x, y); return k.every(i => s[i][0] === s[i][1]); }));
    return { sums: ok(['zero', 'sum']), products: ok(['one', 'prod']) };
  };

  return { NAMES, ADJ, PRESETS, range, greatest, join, brokenMono, rightAdjoint, leftAdjoint, flip, brokenJoin, PEOPLE, CITIES, some, every, pre, inside, escapes, agree, subsets, FUNCTORS, sizes, respects };
})();

(() => {
  const L = window.CatsLogic6_1, { list, verdict, button, mount, register } = window.CatsUI;
  const grid = (title, rows, cols, on, key) => `<div><b>${title}</b><div class="table"><table class="grid-table"><tr><th></th>${cols.map(c => `<th scope="col">${c}</th>`).join('')}</tr>${rows.map((r, i) => `<tr><th scope="row">${r}</th>${cols.map((c, j) => `<td>${button(on(i, j) ? '●' : '', on(i, j), `data-cell="${key},${i},${j}" aria-label="${title}: ${r} goes to ${c}"`)}</td>`).join('')}</tr>`).join('')}</table></div></div>`;
  const steps = (head, rows) => `<div class="table"><table><tr>${head.map(h => `<th>${h}</th>`).join('')}</tr>${rows.map(r => `<tr>${r.map(c => `<td>${c}</td>`).join('')}</tr>`).join('')}</table></div>`;
  const two = (a, b) => `<div class="cols" style="grid-template-columns:repeat(auto-fit,minmax(min(100%,15rem),1fr))">${a}${b}</div>`;

  /* ---------- Edit one arrow, watch its translation ---------- */
  register('x6_1-partner', root => {
    const TITLES = { product: 'Δ ⊣ ×', sum: '+ ⊣ Δ', curry: '– × A ⊣ (–)^A' };
    let mode = 'product';
    const f = { product: { p: [0, 1, 0], q: [0, 2, 1] }, sum: [[0, 1], [2, 0, 1]], curry: [[0, 1], [2, 0]] };
    mount(root, () => {
      const N = L.NAMES[mode], A = L.ADJ[mode], now = f[mode], g = A.toRight(now), back = A.toLeft(g);
      const [left, right] = A.count(Object.fromEntries(Object.entries(N).map(([k, v]) => [k, v.length])));
      let edit, there, home, say;
      if (mode === 'product') {
        const pairs = N.a.flatMap((_, i) => N.b.map((_, j) => [i, j])), pn = ([i, j]) => `(${N.a[i]}, ${N.b[j]})`;
        edit = `<p><b class="hat-c">Left side:</b> one arrow (p, q) : (C, C) → (A, B) of the product category, so two functions.</p>${two(grid('p : C → A', N.c, N.a, (i, j) => now.p[i] === j, 'p'), grid('q : C → B', N.c, N.b, (i, j) => now.q[i] === j, 'q'))}
<p><b class="hat-c">Right side:</b> its translation, one function m : C → A × B.</p>${grid('m : C → A × B', N.c, pairs.map(pn), (i, j) => g[i][0] === pairs[j][0] && g[i][1] === pairs[j][1], 'm')}`;
        there = steps(['x', 'unit: copy', 'then p × q'], N.c.map((x, i) => [x, `(${x}, ${x})`, pn(g[i])]));
        home = steps(['x', 'm(x)', 'counit: first part', 'counit: second part'], N.c.map((x, i) => [x, pn(g[i]), N.a[back.p[i]], N.b[back.q[i]]]));
        say = 'Two functions out of the same set are one function into the pairs.';
      } else if (mode === 'sum') {
        const tags = [...N.a.map(x => `left ${x}`), ...N.b.map(x => `right ${x}`)], split = i => (i < 2 ? [0, i] : [1, i - 2]), val = i => { const [t, k] = split(i); return now[t][k]; };
        edit = `<p><b class="hat-c">Left side:</b> one function f : A + B → C. Its inputs carry a tag.</p>${grid('f : A + B → C', tags, N.c, (i, j) => val(i) === j, 'f')}
<p><b class="hat-c">Right side:</b> its translation, one arrow (p, q) : (A, B) → (C, C) of the product category.</p>${two(grid('p : A → C', N.a, N.c, (i, j) => g.p[i] === j, 'p'), grid('q : B → C', N.b, N.c, (i, j) => g.q[i] === j, 'q'))}`;
        there = steps(['input', 'unit: put on the tag', 'then f'], [...N.a.map((x, i) => [x, `left ${x}`, N.c[g.p[i]]]), ...N.b.map((x, i) => [x, `right ${x}`, N.c[g.q[i]]])]);
        home = steps(['tagged input', 'p + q', 'counit: drop the tag'], tags.map((t, i) => { const [s, k] = split(i), v = N.c[(s ? g.q : g.p)[k]]; return [t, `${s ? 'right' : 'left'} ${v}`, N.c[back[s][k]]]; }));
        say = 'One function out of a tagged union is a pair of functions, one for each tag.';
      } else {
        const inputs = N.z.flatMap((z, i) => N.a.map((a, j) => [i, j, `(${z}, ${a})`])), rows = N.b.flatMap((_, i) => N.b.map((_, j) => [i, j])), rn = ([i, j]) => `${N.b[i]}, ${N.b[j]}`;
        const table = (u, show) => `{${u.map((v, a) => `${N.a[a]} ↦ ${show(v)}`).join(', ')}}`;
        edit = `<p><b class="hat-c">Left side:</b> one function f : Z × A → B. Its input is a pair.</p>${grid('f : Z × A → B', inputs.map(s => s[2]), N.b, (i, j) => now[inputs[i][0]][inputs[i][1]] === j, 'f')}
<p><b class="hat-c">Right side:</b> its translation g : Z → B^A. Each value of g is a whole function on {Mon, Tue}, written here as its two results in order.</p>${grid('g : Z → B^A', N.z, rows.map(rn), (i, j) => g[i][0] === rows[j][0] && g[i][1] === rows[j][1], 'g')}`;
        there = steps(['z', 'unit: wait for a day, then pair', 'then f after it'], N.z.map((z, i) => [z, table(A.unit(i, 2), ([, a]) => `(${z}, ${N.a[a]})`), table(g[i], v => N.b[v])]));
        home = steps(['(z, a)', 'g × id', 'counit: apply'], inputs.map(([i, j, name]) => [name, `(${table(g[i], v => N.b[v])}, ${N.a[j]})`, N.b[back[i][j]]]));
        say = 'A function of a pair is a function that returns functions.';
      }
      return `<h4>One arrow, two sides</h4>
<p>Choose an adjunction. Then change the arrow on either side, and its translation follows. Below, the translation is computed with nothing but the functors, the unit and the counit.</p>
<div class="bar">${Object.entries(TITLES).map(([k, t]) => button(t, k === mode, `data-act="${k}"`)).join('')}</div>
${edit}
<p><b>To the right</b>: unit first, then R applied to the left arrow.</p>${there}
<p><b>To the left</b>: L applied to the right arrow first, then the counit.</p>${home}
<ul class="checks" aria-live="polite"><li>${verdict(true, `The last columns of the second table give the left arrow back. ${say}`)}</li><li>${verdict(left === right, `There are ${left} arrows on the left side and ${right} on the right.`)}</li></ul>`;
    }, d => {
      if (d.act) { mode = d.act; return; }
      if (!d.cell) return false;
      const [k, i, j] = d.cell.split(',').map((v, n) => (n ? +v : v)), now = f[mode];
      if (mode === 'product') { if (k === 'm') { now.p[i] = Math.floor(j / 3); now.q[i] = j % 3; } else now[k][i] = j; }
      else if (mode === 'sum') { if (k === 'f') now[i < 2 ? 0 : 1][i < 2 ? i : i - 2] = j; else now[k === 'p' ? 0 : 1][i] = j; }
      else if (k === 'f') now[Math.floor(i / 2)][i % 2] = j; else now[i] = [Math.floor(j / 3), j % 3];
    });
  });

  /* ---------- Find the adjoint of a function between orders ---------- */
  register('x6_1-galois', root => {
    let which, P, Q, f, side = 'right';
    const load = n => { which = n; [P, Q] = L.PRESETS[n]; f = [...L.PRESETS[n][2]]; };
    load('A line');
    mount(root, () => {
      const right = side === 'right', bad = L.brokenMono(P, Q, f), rows = right ? L.rightAdjoint(P, Q, f) : L.leftAdjoint(P, Q, f);
      const missing = rows.flatMap((r, q) => (r.best === null ? [q] : [])), n = x => P.names[x], m = x => Q.names[x];
      const word = right ? 'largest' : 'smallest', ask = q => (right ? `f(p) ≤ ${m(q)}` : `${m(q)} ≤ f(p)`);
      const table = steps([right ? 'q' : 'q', right ? 'all p with f(p) ≤ q' : 'all p with q ≤ f(p)', `the ${word} of them`], rows.map((r, q) => [m(q), r.set.length ? list(r.set.map(n)) : 'none', r.best === null ? `<span class="no">✗ ${r.set.length ? `no ${word} one` : 'nothing to choose from'}</span>` : `<b>${n(r.best)}</b>`]));
      let text;
      if (bad) text = `<li>${verdict(false, `f does not respect the order: ${n(bad[0])} ≤ ${n(bad[1])}, but f(${n(bad[0])}) = ${m(f[bad[0]])} is not ≤ f(${n(bad[1])}) = ${m(f[bad[1]])}. So f is no functor, and the question about adjoints does not arise. Repair this first.`)}</li>`;
      else if (!missing.length) text = `<li>${verdict(true, `f respects the order.`)}</li><li>${verdict(true, `Every q has a ${word} p. So f has a <b>${side} adjoint</b>: ${rows.map((r, q) => `${m(q)} ↦ ${n(r.best)}`).join('; ')}.`)}</li><li>${verdict(true, `The two questions “${right ? 'f(p) ≤ q' : 'q ≤ f(p)'}” and “${right ? 'p ≤ g(q)' : 'g(q) ≤ p'}” agree for all ${P.names.length * Q.names.length} pairs.`)}</li>`;
      else {
        const j = L.brokenJoin(right ? P : L.flip(P), right ? Q : L.flip(Q), f), bound = right ? 'least upper bound' : 'greatest lower bound', end = right ? 'smallest' : 'largest';
        const PP = right ? P : L.flip(P), QQ = right ? Q : L.flip(Q);
        const why = !j.length ? `f sends the ${end} element ${n(L.join(PP, []))} to ${m(f[L.join(PP, [])])}, and not to the ${end} element ${m(L.join(QQ, []))}.`
          : `${n(j[0])} and ${n(j[1])} have the ${bound} ${n(L.join(PP, j))}, which goes to ${m(f[L.join(PP, j)])}. But ${m(f[j[0]])} and ${m(f[j[1]])} have the ${bound} ${m(L.join(QQ, [f[j[0]], f[j[1]]]))}.`;
        text = `<li>${verdict(true, 'f respects the order.')}</li><li>${verdict(false, `There is no ${side} adjoint. It fails at q = ${list(missing.map(m))}: among the p with ${ask(missing[0])} there is no ${word} one.`)}</li><li>The reason in terms of f: ${why} So f does not preserve all ${right ? 'colimits' : 'limits'} of the order.</li>`;
      }
      return `<h4>Find the adjoint</h4>
<p>Change f by clicking. For each q the table looks for the best p. If there is one for every q, these are the values of the adjoint.</p>
<div class="bar">${Object.keys(L.PRESETS).map(k => button(k, k === which, `data-act="load:${k}"`)).join('')}</div>
<div class="bar">${button('Look for a right adjoint of f', right, 'data-act="right"')}${button('Look for a left adjoint of f', !right, 'data-act="left"')}</div>
${two(grid('f', P.names, Q.names, (i, j) => f[i] === j, 'f'), table)}
<ul class="checks" aria-live="polite">${text}</ul>`;
    }, d => {
      if (d.act?.startsWith('load:')) return load(d.act.slice(5));
      if (d.act) { side = d.act; return; }
      if (!d.cell) return false;
      const [, i, j] = d.cell.split(',');
      f[+i] = +j;
    });
  });

  /* ---------- Some and all ---------- */
  register('x6_1-image', root => {
    let f = [0, 0, 1, 2, 2], S = [true, true, true, true, false], T = [true, true, false, false];
    const set = (names, V) => { const m = names.filter((_, i) => V[i]); return m.length ? `{${m.join(', ')}}` : '∅'; };
    mount(root, () => {
      const n = L.CITIES.length, ex = L.some(f, S, n), al = L.every(f, S, n), pr = L.pre(f, T), { pairs, good } = L.agree(f, n);
      const q = (A, B, names, a, b) => { const out = L.escapes(A, B); return verdict(!out.length, `${a} ⊆ ${b}${out.length ? `: no, because of ${list(out.map(i => names[i]))}` : ': yes'}`); };
      const toggles = (names, V, k) => `<div class="bar">${names.map((x, i) => button(x, V[i], `data-act="${k}:${i}"`)).join('')}</div>`;
      const row = y => {
        const who = L.PEOPLE.filter((_, x) => f[x] === y), inS = L.PEOPLE.filter((_, x) => f[x] === y && S[x]);
        return [L.CITIES[y], who.length ? list(who) : 'nobody', inS.length ? list(inS) : 'none', ex[y] ? '<span class="ok">✓</span>' : '<span class="no">✗</span>', al[y] ? `<span class="ok">✓</span>${who.length ? '' : ' (nobody to object)'}` : '<span class="no">✗</span>'];
      };
      return `<h4>Some of them, or all of them</h4>
<p>f says where each person lives. Choose a set S of people and a set T of cities. You can also move people.</p>
<b>S, people</b>${toggles(L.PEOPLE, S, 'S')}<b>T, cities</b>${toggles(L.CITIES, T, 'T')}
${grid('f', L.PEOPLE, L.CITIES, (i, j) => f[i] === j, 'f')}
${steps(['city', 'who lives there', 'of these in S', '∃: somebody in S', '∀: everybody in S'], L.range(n).map(row))}
<ul class="checks" aria-live="polite">
<li>∃<sub>f</sub> S = ${set(L.CITIES, ex)}, &nbsp; f*T = ${set(L.PEOPLE, pr)}, &nbsp; ∀<sub>f</sub> S = ${set(L.CITIES, al)}</li>
<li><b>First pair of questions</b></li><li>${q(ex, T, L.CITIES, '∃<sub>f</sub> S', 'T')}</li><li>${q(S, pr, L.PEOPLE, 'S', 'f*T')}</li>
<li><b>Second pair of questions</b></li><li>${q(pr, S, L.PEOPLE, 'f*T', 'S')}</li><li>${q(T, al, L.CITIES, 'T', '∀<sub>f</sub> S')}</li>
<li>${verdict(good === pairs, `For this f, both pairs of questions agree for all ${pairs} choices of S and T.`)}</li></ul>`;
    }, d => {
      if (d.act) { const [k, i] = d.act.split(':'); const V = k === 'S' ? S : T; V[+i] = !V[+i]; return; }
      if (!d.cell) return false;
      const [, i, j] = d.cell.split(',');
      f[+i] = +j;
    });
  });

  /* ---------- Sizes ---------- */
  register('x6_1-sizes', root => {
    let name = '– × A', a = 2, x = 2, y = 1;
    const num = v => (v === null ? 'infinitely many' : String(v));
    mount(root, () => {
      const s = L.sizes(name, a, x, y), r = L.respects(name, a), isList = name === 'List', shown = name.replace('–', 'X');
      const line = (label, [p, q], both) => [label, num(p), num(q), p === null && q === null ? 'infinite on both sides, so sizes do not decide' : p !== q ? '<span class="no">✗ different</span>' : both ? '<span class="ok">✓ equal here</span>' : '<span class="ok">✓ equal</span>'];
      const pick = (label, v, k) => `<div class="bar"><b>${label}</b> ${[0, 1, 2, 3].map(i => button(String(i), v === i, `data-act="${k}:${i}" aria-label="${label} ${i}"`)).join('')}</div>`;
      const table = keys => steps(['', 'the functor on the whole', 'put together from the parts', ''], keys.map(([k, l, b]) => line(l, s[k], b)));
      const left = r.sums ? `The functor respects ∅ and + for all sizes that the program tried (0 to 4). Sizes prove nothing, but here there really is a <b>right adjoint</b>: ${name === '– × A' ? '(–)^A' : name === '(–)^A' ? 'for A with one element, B^A is a copy of B, and the functor is the identity in disguise' : 'adding ∅ changes nothing, so the functor is the identity in disguise'}.`
        : 'The functor does not respect ∅ and +. So it is <b>not a left adjoint</b>: it has no right adjoint.';
      const right = r.products ? `The functor respects 1 and × for all sizes that the program tried. And there really is a <b>left adjoint</b>: ${name === '(–)^A' ? '– × A' : name === '– × A' ? 'for A with one element, B × A is a copy of B, and the functor is the identity in disguise' : 'the functor is the identity in disguise'}.`
        : 'The functor does not respect 1 and ×. So it is <b>not a right adjoint</b>: it has no left adjoint.';
      const hint = (keys, ok) => (!ok && keys.every(k => s[k][0] === s[k][1]) ? ' (With the sizes chosen now nothing is wrong. Try others.)' : '');
      return `<h4>Can this functor have an adjoint?</h4>
<p>Choose a functor on sets, and sizes for the sets. Left adjoints must respect ∅ and +. Right adjoints must respect the one-element set 1 and ×. The table compares numbers of elements.</p>
<div class="bar">${Object.keys(L.FUNCTORS).map(k => button(k, k === name, `data-act="F:${k}"`)).join('')}</div>
${isList ? '' : pick('Size of A:', a, 'a')}${pick('Size of X:', x, 'x')}${pick('Size of Y:', y, 'y')}
<p>Now F(X) = ${shown}${isList ? ' X' : `, with ${a} element${a === 1 ? '' : 's'} in A`}.</p>
<b>Test for a left adjoint</b>${table([['zero', 'F(∅) against ∅'], ['sum', 'F(X + Y) against F(X) + F(Y)', true]])}
<p aria-live="polite">${verdict(r.sums, left + hint(['zero', 'sum'], r.sums))}</p>
<b>Test for a right adjoint</b>${table([['one', 'F(1) against 1'], ['prod', 'F(X × Y) against F(X) × F(Y)', true]])}
<p aria-live="polite">${verdict(r.products, right + hint(['one', 'prod'], r.products))}</p>`;
    }, d => {
      if (!d.act) return false;
      const i = d.act.indexOf(':'), k = d.act.slice(0, i), v = d.act.slice(i + 1);
      if (k === 'F') name = v; else if (k === 'a') a = +v; else if (k === 'x') x = +v; else y = +v;
    });
  });
})();
