// Interactive parts of Lecture 8.1. CatsLogic8_1 is pure and tested in test/8.1.test.mjs.
window.CatsLogic8_1 = (() => {
  const { functions } = window.CatsLogic;
  // A function from a small set to B is the list of its values. all(a, b) lists every function from a inputs to b outputs.
  const all = (a, b) => [...functions(a, b)];
  const key = row => row.join('');

  // A candidate for the function object B^A is a list of rows: row z lists act(z, a) for every a.
  // h : X -> Z works if every x goes to a z with the same row, so the choices multiply.
  const explanations = (X, Z) => X.reduce((n, x) => n * Z.filter(z => key(z) === key(x)).length, 1);
  const flaws = (Z, a, b) => {
    const count = f => Z.filter(z => key(z) === key(f)).length, fs = all(a, b);
    return { missing: fs.filter(f => count(f) === 0), repeated: fs.filter(f => count(f) > 1) };
  };
  // All pretenders with n points, sorted by their number of explanations.
  const survey = (Z, n, a, b) => {
    const fs = all(a, b), out = { total: 0, none: 0, one: 0, many: 0 };
    for (const pick of functions(n, fs.length)) { const e = explanations(pick.map(i => fs[i]), Z); out.total++; out[e === 0 ? 'none' : e === 1 ? 'one' : 'many']++; }
    return out;
  };

  // g is a table g[z][a]. Currying reads it row by row: h[z] is the number of the function in all(a, b).
  const curry = (g, a, b) => g.map(row => all(a, b).findIndex(f => key(f) === key(row)));
  const uncurry = (h, a, b) => h.map(i => [...all(a, b)[i]]);
  const columns = g => (g[0] ?? []).map((_, a) => g.map(row => row[a]));

  // Orders in which every two elements have a greatest lower bound (the product).
  const order = o => {
    const n = o.names.length, le = o.names.map((_, i) => o.names.map((_, j) => i === j));
    for (const [i, j] of o.covers) le[i][j] = true;
    for (let k = 0; k < n; k++) for (let i = 0; i < n; i++) for (let j = 0; j < n; j++) if (le[i][k] && le[k][j]) le[i][j] = true;
    const ids = o.names.map((_, i) => i), greatest = xs => xs.find(x => xs.every(y => le[y][x])) ?? null;
    const meet = (a, b) => greatest(ids.filter(z => le[z][a] && le[z][b]));
    const fits = (a, b) => ids.filter(z => le[meet(z, a)][b]);
    return { le: (i, j) => le[i][j], ids, top: greatest(ids), meet, fits, exp: (a, b) => greatest(fits(a, b)), rivals: (a, b) => { const f = fits(a, b); return f.filter(x => !f.some(y => y !== x && le[x][y])); } };
  };
  const ORDERS = [
    { name: 'Numbers 1 to 5 with ≤', names: ['1', '2', '3', '4', '5'], pos: [[0, 4], [0, 3], [0, 2], [0, 1], [0, 0]], covers: [[0, 1], [1, 2], [2, 3], [3, 4]], start: [3, 1],
      note: 'In a line the function object is the top if A ≤ B, and B itself if not.' },
    { name: 'Subsets of {a, b, c} with ⊆', names: ['∅', 'a', 'b', 'c', 'ab', 'ac', 'bc', 'abc'], pos: [[0, 3], [-1, 2], [0, 2], [1, 2], [-1, 1], [0, 1], [1, 1], [0, 0]], covers: [[0, 1], [0, 2], [0, 3], [1, 4], [1, 5], [2, 4], [2, 6], [3, 5], [3, 6], [4, 7], [5, 7], [6, 7]], start: [4, 6],
      note: 'Here the function object from A to B is the set of all points that are outside A or inside B.' },
    { name: 'Divisors of 12, “divides”', names: ['1', '2', '3', '4', '6', '12'], pos: [[0, 3], [-1, 2], [1, 2], [-1, 1], [1, 1], [0, 0]], covers: [[0, 1], [0, 2], [1, 3], [1, 4], [2, 4], [3, 5], [4, 5]], start: [3, 4],
      note: 'The product of two numbers is their greatest common divisor here. Every function object exists.' },
    { name: 'The diamond', names: ['0', 'x', 'y', 'z', '1'], pos: [[0, 2], [-1, 1], [0, 1], [1, 1], [0, 0]], covers: [[0, 1], [0, 2], [0, 3], [1, 4], [2, 4], [3, 4]], start: [1, 2],
      note: 'The diamond has a terminal object (1) and all products. It is still not cartesian closed.' },
  ];
  return { all, key, explanations, flaws, survey, curry, uncurry, columns, order, ORDERS };
})();

(() => {
  const L = window.CatsLogic8_1, U = window.CatsUI;
  if (!U) return;
  const { list, verdict, button, mount, drawSets } = U;
  const sub = n => String(n).replace(/\d/g, d => '₀₁₂₃₄₅₆₇₈₉'[d]);
  const sup = n => String(n).replace(/\d/g, d => '⁰¹²³⁴⁵⁶⁷⁸⁹'[d]);
  const plural = (n, one, many = one + 's') => `${n} ${n === 1 ? one : many}`;

  U.register('x8_1-candidate', root => {
    const presets = { 'Too small': [[0, 0], [0, 1]], 'All functions': [[0, 0], [0, 1], [1, 0], [1, 1]], 'Too big': [[0, 0], [0, 1], [1, 0], [1, 1], [1, 0]], 'Both flaws': [[0, 1], [0, 1], [1, 1], [1, 1]], 'Empty': [] };
    const V = ['T', 'F'], show = f => `1 ↦ ${V[f[0]]}, 2 ↦ ${V[f[1]]}`;
    let which = 'Both flaws', Z = structuredClone(presets[which]);
    mount(root, () => {
      const { missing, repeated } = L.flaws(Z, 2, 2), good = !missing.length && !repeated.length, z = i => 'z' + sub(i + 1);
      const rows = Z.map((r, i) => {
        const twins = Z.flatMap((s, j) => (j !== i && L.key(s) === L.key(r) ? [z(j)] : []));
        return `<tr><th scope="row">${z(i)}</th>${r.map((v, a) => `<td>${button(V[v], null, `data-act="set:${i},${a}" aria-label="act of ${z(i)} and ${a + 1} is ${V[v]}. Change it"`)}</td>`).join('')}<td class="${twins.length ? 'clash' : ''}">${show(r)}${twins.length ? ` (like ${list(twins)})` : ''}</td></tr>`;
      }).join('');
      const table = [0, 1, 2, 3].map(n => { const s = L.survey(Z, n, 2, 2); return `<tr><td>${n}</td><td>${s.total}</td><td class="${s.none ? 'clash' : ''}">${s.none}</td><td>${s.one}</td><td class="${s.many ? 'clash' : ''}">${s.many}</td></tr>`; }).join('');
      return `<h4>Build a function object by hand</h4>
<p>A = {1, 2} and B = {T, F}. You build a candidate: a set Z and an arrow act : Z × A → B. Click a value to change it. Each row says how one point of Z behaves when it gets an argument.</p>
<div class="bar">${Object.keys(presets).map(k => button(k, k === which, `data-act="load:${k}"`)).join('')}</div>
<div class="table"><table class="grid-table"><tr><th scope="col">act</th><th scope="col">1</th><th scope="col">2</th><th scope="col">behaves like the function</th></tr>${rows || '<tr><td colspan="4">Z is empty</td></tr>'}</table></div>
<div class="bar">${button('Add a point', null, `data-act="add"${Z.length > 5 ? ' disabled' : ''}`)}${button('Remove the last', null, `data-act="drop"${Z.length ? '' : ' disabled'}`)}</div>
<ul class="checks" aria-live="polite">
<li>${verdict(!missing.length, missing.length ? `Existence fails. A pretender with one point that behaves like “${show(missing[0])}” has nowhere to go.${missing.length > 1 ? ` (${missing.length} of the 4 functions are missing.)` : ''}` : 'Existence holds: each of the 4 functions occurs as a row.')}</li>
<li>${verdict(!repeated.length, repeated.length ? `Uniqueness fails. A pretender with one point that behaves like “${show(repeated[0])}” has several places to go, and act cannot tell them apart.` : 'Uniqueness holds: no two points behave alike.')}</li>
<li>${good ? '<b class="ok">Z with this act is a function object Bᴬ.</b> Its points stand for the 4 functions, whatever the points are called. The order of the rows does not matter either.' : `<b>Z with this act is not a function object.</b>${Z.length === 4 ? ' It has 4 points, which is the right number. That is not enough: act matters too.' : ''}`}</li></ul>
<div class="table"><table><tr><th>Points in the pretender</th><th>Number of pretenders</th><th>with no h</th><th>with exactly one h</th><th>with several h</th></tr>${table}</table></div>
<p>${good ? 'Every pretender in the table has exactly one h.' : 'For a function object, the columns “with no h” and “with several h” must be 0 in every row.'} The pretender without points always has exactly one h, the empty function.</p>`;
    }, d => {
      const k = d.act.split(':')[0], v = d.act.slice(k.length + 1);
      if (k === 'load') { which = v; Z = structuredClone(presets[v]); return; }
      which = null;
      if (k === 'add') Z.push([0, 0]); else if (k === 'drop') Z.pop();
      else { const [i, a] = v.split(',').map(Number); Z[i][a] = 1 - Z[i][a]; }
    });
  });

  U.register('x8_1-curry', root => {
    const Z = ['x', 'y', 'z'], F = L.all(2, 2), name = i => `“${L.key(F[i])}”`, spell = i => `1 ↦ ${F[i][0]}, 2 ↦ ${F[i][1]}`;
    let g = [[0, 1], [1, 1], [0, 0]], sel = null, at = [0, 1], news = 'Change one side and watch the other.';
    mount(root, () => {
      const h = L.curry(g, 2, 2), k = L.columns(g), [cz, ca] = at;
      const cells = Z.map((n, i) => `<tr><th scope="row">${n}</th>${[0, 1].map(a => `<td class="${i === cz && a === ca ? 'hot' : ''}">${button(g[i][a], null, `data-act="g:${i},${a}" aria-label="g(${n}, ${a + 1}) is ${g[i][a]}. Change it"`)}</td>`).join('')}</tr>`).join('');
      const arrows = h.map((f, i) => ({ from: [0, i], to: [1, f], cls: i === cz ? 'hot' : 'a' }));
      return `<h4>One arrow, two descriptions</h4>
<p>Z = {x, y, z}, A = {1, 2}, B = {0, 1}. The table is g : Z × A → B, one value for each pair. The picture is h : Z → Bᴬ. The dot “01” is the function with 1 ↦ 0 and 2 ↦ 1. Click a value of g, or move an arrow of h: click a point of Z, then a function.</p>
<div class="cols"><div>${drawSets([{ name: 'Z', items: Z }, { name: 'Bᴬ', items: F.map(L.key) }], arrows, c => c === 0 || sel !== null, sel === null ? null : [0, sel])}</div>
<div class="table"><table class="grid-table"><tr><th scope="col">g</th><th scope="col">1</th><th scope="col">2</th></tr>${cells}</table></div></div>
<p aria-live="polite">${sel === null ? news : `Now click the function that ${Z[sel]} should go to, or click ${Z[sel]} again to cancel.`}</p>
<ul class="checks">
<li><b>At the highlighted cell:</b> g(${Z[cz]}, ${ca + 1}) = ${g[cz][ca]}. The other way: h(${Z[cz]}) is the function ${name(h[cz])} (${spell(h[cz])}), and eval(${name(h[cz])}, ${ca + 1}) = ${F[h[cz]][ca]}. ${verdict(g[cz][ca] === F[h[cz]][ca], 'The same.')}</li>
<li><b>By rows:</b> h sends ${list(Z.map((n, i) => `${n} to ${name(h[i])}`))}.</li>
<li><b>By columns:</b> the other argument can wait instead. That gives k : A → Bᶻ, with 1 ↦ “${L.key(k[0])}” and 2 ↦ “${L.key(k[1])}” (the values at x, y, z).</li>
<li><b>Counting:</b> g has 6 cells with 2 choices each, 2⁶ = 64. h has 3 points with 4 choices each, 4³ = 64.</li></ul>
<div class="bar">${button('Next cell', null, 'data-act="next"')}</div>`;
    }, d => {
      if (d.act === 'next') { const n = (at[0] * 2 + at[1] + 1) % 6; at = [n >> 1, n & 1]; return; }
      if (d.act) {
        const [z, a] = d.act.slice(2).split(',').map(Number), old = L.curry(g, 2, 2)[z];
        g[z][a] = 1 - g[z][a]; at = [z, a]; sel = null;
        news = `You changed one value, g(${Z[z]}, ${a + 1}). In h one arrow moved: ${Z[z]} went to ${name(old)} and now goes to ${name(L.curry(g, 2, 2)[z])}.`;
        return;
      }
      const [c, i] = d.dot.split(',').map(Number);
      if (c === 0) { sel = sel === i ? null : i; return; }
      if (sel === null) return false;
      const was = L.key(g[sel]);
      g[sel] = [...F[i]]; at = [sel, at[1]];
      news = was === L.key(F[i]) ? `${Z[sel]} already went to ${name(i)}, so nothing changed.` : `You moved one arrow of h. In g the whole row of ${Z[sel]} was replaced: ${was.split('').join(', ')} became ${L.key(F[i]).split('').join(', ')}.`;
      sel = null;
    });
  });

  U.register('x8_1-count', root => {
    let a = 2, b = 3;
    const pick = (label, v, k) => `<div class="bar"><span>${label}</span>${[0, 1, 2, 3].map(n => button(n, n === v, `data-act="${k}:${n}" aria-label="${label} ${n}"`)).join('')}</div>`;
    mount(root, () => {
      const fs = L.all(a, b), names = 'pqr'.slice(0, b).split(''), n = fs.length;
      let why;
      if (a === 0) why = `A is empty, so there is no input to decide about. There is one function, the empty one (Haskell: absurd). This is why b⁰ = 1${b === 0 ? ', and why 0⁰ has to be 1 here: the empty set has an identity function' : ''}.`;
      else if (b === 0) why = `B is empty, but A has ${plural(a, 'input')} waiting for a value. No function exists.`;
      else if (b === 1) why = `There is only one possible value, so every input gets it. One function: the constant one.`;
      else if (a === 1) why = `One input. A function is one choice of a value of B, so there are as many functions as elements of B: b¹ = b.`;
      else why = `${a} inputs, each with ${b} choices that do not influence each other: ${Array(a).fill(b).join(' · ')} = ${n}.`;
      const m = L.all(b, a).length;
      return `<h4>Count the functions</h4>
${pick('Elements in A (inputs):', a, 'a')}${pick('Elements in B (outputs):', b, 'b')}
<p aria-live="polite"><b>${plural(n, 'function')} from A to B: ${b}${sup(a)} = ${n}.</b> ${why}</p>
<p>${n ? `All of them${a ? `, each written as its values at ${list(['1', '2', '3'].slice(0, a))}` : ''}: ${fs.map(f => `<code>${a ? `(${f.map(i => names[i]).join(', ')})` : '( )'}</code>`).join(' ')}` : 'There is nothing to list.'}</p>
<p>${a === b ? 'Swapping A and B changes nothing here, because they have the same size.' : `The other way round, from B to A, there are ${a}${sup(b)} = ${m}. ${m === n ? 'The same number, by coincidence.' : 'So it matters which one goes upstairs.'}`}</p>
<p>${a < 3 ? `One more input would multiply the number by ${b}, to ${b}${sup(a + 1)} = ${n * b}.` : b ? `One input fewer divides the number by ${b}.` : 'With B empty, the only way to get a function is to have no inputs at all.'}</p>`;
    }, d => { const [k, v] = d.act.split(':'); if (k === 'a') a = +v; else b = +v; });
  });

  const marker = '<defs><marker id="mh" viewBox="0 0 10 10" refX="8" refY="5" markerWidth="8" markerHeight="8" markerUnits="userSpaceOnUse" orient="auto"><path d="M1,1 L9,5 L1,9" fill="none" stroke="context-stroke" stroke-width="1.5"/></marker></defs>';
  U.register('x8_1-order', root => {
    let k = 1, ab = [...L.ORDERS[1].start], active = 0;
    const draw = mount(root, () => {
      const o = L.ORDERS[k], O = L.order(o), [a, b] = ab, nm = i => o.names[i], fits = O.fits(a, b), e = O.exp(a, b), arrow = O.le(a, b);
      const at = i => [150 + o.pos[i][0] * 95, 34 + o.pos[i][1] * 72], H = 68 + Math.max(...o.pos.map(p => p[1])) * 72;
      const edges = o.covers.map(([i, j]) => { const [x1, y1] = at(i), [x2, y2] = at(j), l = Math.hypot(x2 - x1, y2 - y1), ux = (x2 - x1) / l, uy = (y2 - y1) / l; return `<g class="map"><path d="M${x1 + ux * 20},${y1 + uy * 20} L${x2 - ux * 22},${y2 - uy * 22}" marker-end="url(#mh)"/></g>`; }).join('');
      const dots = o.names.map((n, i) => {
        const [x, y] = at(i), role = [i === a ? 'A' : '', i === b ? 'B' : ''].filter(Boolean).join(' = '), best = i === e, cand = fits.includes(i);
        const style = best ? 'stroke:var(--good);stroke-width:5' : cand ? 'stroke:var(--cat);stroke-width:3' : '';
        return `<g class="dot${role ? ' sel' : ''}" role="button" tabindex="0" aria-pressed="${!!role}" aria-label="${n}${role ? `, chosen as ${role}` : ''}${best ? ', the function object' : cand ? ', a candidate' : ''}" data-dot="${i}"><circle cx="${x}" cy="${y}" r="17" style="${style}"/><text x="${x}" y="${y + 4.5}">${n}</text>${role ? `<text x="${x + 23}" y="${y - 9}" style="fill:var(--ink);text-anchor:start;font-weight:700">${role}</text>` : ''}</g>`;
      }).join('');
      const rows = O.ids.map(z => { const m = O.meet(z, a), ok = O.le(m, b); return `<tr><td>${nm(z)}</td><td>${nm(m)}</td><td>${ok ? '<span class="ok">✓ candidate</span>' : '<span class="no">✗</span>'}</td></tr>`; }).join('');
      const result = e === null ? verdict(false, `<b>There is no function object from ${nm(a)} to ${nm(b)}.</b> The candidates ${list(O.rivals(a, b).map(nm))} have nothing above them that is a candidate too, and neither has an arrow to the other. So no candidate beats all others.`)
        : verdict(true, `<b>The function object from ${nm(a)} to ${nm(b)} is ${nm(e)}.</b> Every candidate has an arrow to it.`);
      const compare = `The hom-set from ${nm(a)} to ${nm(b)} is a set with ${arrow ? 'one element' : 'no element'}, since A → B ${arrow ? 'is an arrow here' : 'is not an arrow here'}. ${e === null ? 'The hom-set exists all the same.' : `The function object is ${nm(e)}, an object of this order. ${arrow ? 'It is the top, as it always is when there is an arrow A → B.' : 'It is not the top, as always when there is no arrow A → B. It is the largest object whose product with A has an arrow to B.'}`}`;
      return `<h4>Function objects without functions</h4>
<p>Each picture is an order, seen as a category. The product of two objects is the largest one below both. An object z is a candidate for the function object if z × A → B is an arrow. The function object is the largest candidate. Choose A and B.</p>
<div class="bar"><label>Order: <select>${L.ORDERS.map((q, i) => `<option value="${i}"${i === k ? ' selected' : ''}>${q.name}</option>`).join('')}</select></label></div>
<div class="bar">${button('Choose A', active === 0, 'data-act="0"')}${button('Choose B', active === 1, 'data-act="1"')}</div>
<div class="cols"><svg viewBox="0 0 300 ${H}" style="max-width:380px;margin:auto">${marker}${edges}${dots}</svg>
<div class="table"><table><tr><th>z</th><th>z × A</th><th>arrow to B?</th></tr>${rows}</table></div></div>
<ul class="checks" aria-live="polite"><li>A = ${nm(a)}, B = ${nm(b)}. ${result}</li><li><b>Compare:</b> ${compare}</li></ul>
<p>${o.note}</p>`;
    }, d => { if (d.act) active = +d.act; else if (d.dot) { ab[active] = +d.dot; active = 1 - active; } else return false; });
    root.addEventListener('change', e => { k = +e.target.value; ab = [...L.ORDERS[k].start]; active = 0; draw(); root.querySelector('select').focus(); });
  });
})();
