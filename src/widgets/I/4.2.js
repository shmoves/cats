// Interactive parts of Lecture 4.2. CatsLogic4_2 is pure and tested in test/4.2.test.mjs.
window.CatsLogic4_2 = (() => {
  // The six pairs of A × B with A = {1, 2, 3} and B = {T, F}. A cell is an index into this list.
  const A = ['1', '2', '3'], B = ['T', 'F'];
  const CELLS = A.flatMap((_, a) => B.map((_, b) => [a, b]));
  const cellOf = (a, b) => a * B.length + b;
  // A candidate is a list of points [name, p, q]. Its points over a cell are those with p = a and q = b.
  const over = (cand, a, b) => cand.flatMap(([, p, q], i) => (p === a && q === b ? [i] : []));
  // How many m : X -> C satisfy p m = p' and q m = q'? Each x chooses freely among the points over its cell.
  const mediators = (X, C) => X.reduce((n, [a, b]) => n * over(C, a, b).length, 1);
  const TARGETS = {
    'All pairs': { points: CELLS.map(([a, b]) => [`(${A[a]},${B[b]})`, a, b]), about: 'C is the set of pairs, with the first and the second part as projections.' },
    'Numbers, q always T': { points: A.map((n, a) => [n, a, 0]), about: 'C = {1, 2, 3} with p(c) = c and q(c) = T. This is the lecture’s Int, cut down to three numbers.' },
    'Triples': { points: CELLS.flatMap(([a, b]) => ['u', 'v'].map(y => [`(${A[a]},${y},${B[b]})`, a, b])), about: 'C is the set of triples (x, y, b), where y is a redundant part, u or v. The projections ignore it.' },
    'Six numbers': { points: [0, 1, 2, 3, 4, 5].map(n => [String(n), Math.floor(n / 2), n % 2]), about: 'C = {0, …, 5}, with p(c) = c/2 + 1 (rounding c/2 down), and q(c) = T for even c, F for odd c. There is no pair in sight.' },
    'Six other numbers': { points: [[0, 0], [0, 0], [1, 0], [1, 1], [2, 0], [2, 0]].map(([a, b], n) => [String(n), a, b]), about: 'C = {0, …, 5} and p(c) = c/2 + 1 as before (rounding c/2 down), but now q(c) = F only for c = 3.' },
  };
  // counts[i] = number of points of C over cell i. Of all pretenders with n points, how many have 0, 1, several mediators?
  const survey = (counts, n) => {
    const total = counts.length ** n, some = counts.filter(c => c > 0).length ** n, one = counts.filter(c => c === 1).length ** n;
    return { total, none: total - some, one, many: some - one };
  };

  // Orders. up[i] lists the elements directly above i; pos is for drawing.
  const order = o => {
    const n = o.names.length, le = o.names.map((_, i) => o.names.map((_, j) => i === j));
    for (const [i, j] of o.covers) le[i][j] = true;
    for (let k = 0; k < n; k++) for (let i = 0; i < n; i++) for (let j = 0; j < n; j++) if (le[i][k] && le[k][j]) le[i][j] = true;
    const candidates = (a, b) => o.names.flatMap((_, c) => (le[c][a] && le[c][b] ? [c] : []));
    return { le: (i, j) => le[i][j], candidates, products: (a, b) => { const cs = candidates(a, b); return cs.filter(c => cs.every(d => le[d][c])); } };
  };
  const ORDERS = [
    { name: 'Numbers 1 to 5 with ≤', rel: '≤', names: ['1', '2', '3', '4', '5'], pos: [[0, 4], [0, 3], [0, 2], [0, 1], [0, 0]], covers: [[0, 1], [1, 2], [2, 3], [3, 4]], start: [1, 3],
      note: 'In a line, any two objects can be compared, and the product is the smaller one.' },
    { name: 'Divisors of 12, “divides”', rel: 'divides', names: ['1', '2', '3', '4', '6', '12'], pos: [[0, 3], [-1, 2], [1, 2], [-1, 1], [1, 1], [0, 0]], covers: [[0, 1], [0, 2], [1, 3], [1, 4], [2, 4], [3, 5], [4, 5]], start: [3, 4],
      note: 'Here the product is the greatest common divisor. The categorical product of 4 and 6 is 2, and not 24.' },
    { name: 'Subsets of {a, b, c} with ⊆', rel: '⊆', names: ['∅', 'a', 'b', 'c', 'ab', 'ac', 'bc', 'abc'], pos: [[0, 3], [-1, 2], [0, 2], [1, 2], [-1, 1], [0, 1], [1, 1], [0, 0]], covers: [[0, 1], [0, 2], [0, 3], [1, 4], [1, 5], [2, 4], [2, 6], [3, 5], [3, 6], [4, 7], [5, 7], [6, 7]], start: [4, 6],
      note: 'Here the product is the intersection ∩. It is not the set of pairs: which product you get depends on the category, and in this one the arrows are inclusions, not all functions.' },
    { name: 'Two rivals', rel: '≤', names: ['x', 'y', 's', 't'], pos: [[-1, 1], [1, 1], [-1, 0], [1, 0]], covers: [[0, 2], [0, 3], [1, 2], [1, 3]], start: [2, 3],
      note: 'x and y are both below s and below t, and neither is below the other. A category can have candidates and still have no product.' },
    { name: 'Two strangers', rel: '≤', names: ['s', 't'], pos: [[-1, 0], [1, 0]], covers: [], start: [0, 1],
      note: 'No object has arrows to both s and t, so there is not even a candidate.' },
  ];

  // The opposite of a category in the format of CatsLogic.category.
  const flip = s => (s.endsWith('ᵒᵖ') ? s.slice(0, -2) : s + 'ᵒᵖ');
  const opposite = c => ({ objects: c.objects, arrows: c.arrows.map(([n, from, to]) => [flip(n), to, from]),
    table: Object.fromEntries(Object.entries(c.table).map(([k, r]) => { const [g, f] = k.split(' '); return [`${flip(f)} ${flip(g)}`, r.startsWith('id') ? r : flip(r)]; })) });
  const PATH = { objects: [['A', 0, 0], ['B', 1, 1], ['C', 2, 0]], arrows: [['f', 'A', 'B'], ['g', 'B', 'C'], ['h', 'A', 'C']], table: { 'g f': 'h' } };
  const special = C => objs => ({
    initial: objs.filter(x => objs.every(y => C.arrows.filter(a => a.from === x && a.to === y).length === 1)),
    terminal: objs.filter(x => objs.every(y => C.arrows.filter(a => a.from === y && a.to === x).length === 1)) });
  return { A, B, CELLS, cellOf, over, mediators, TARGETS, survey, order, ORDERS, opposite, PATH, special };
})();

(() => {
  const L = window.CatsLogic4_2, U = window.CatsUI;
  if (!U) return;
  const { list, verdict, button, mount } = U;
  const sub = n => String(n).replace(/\d/g, d => '₀₁₂₃₄₅₆₇₈₉'[d]);
  const pairName = (a, b) => `(${L.A[a]}, ${L.B[b]})`;
  const marker = '<defs><marker id="mh" viewBox="0 0 10 10" refX="8" refY="5" markerWidth="8" markerHeight="8" markerUnits="userSpaceOnUse" orient="auto"><path d="M1,1 L9,5 L1,9" fill="none" stroke="context-stroke" stroke-width="1.5"/></marker></defs>';

  U.register('x4_2-op', root => {
    let op = false, walk = [];
    mount(root, () => {
      const c = op ? L.opposite(L.PATH) : L.PATH, C = window.CatsLogic.category(c), s = L.special(C)(c.objects.map(o => o[0]));
      const cat = op ? 'the opposite category' : 'the original category', pos = Object.fromEntries(c.objects.map(([n, x, y]) => [n, [60 + x * 140, 40 + y * 110]]));
      const lines = c.arrows.map(([n, from, to]) => {
        const [x1, y1] = pos[from], [x2, y2] = pos[to], l = Math.hypot(x2 - x1, y2 - y1), ux = (x2 - x1) / l, uy = (y2 - y1) / l;
        const d = `M${x1 + ux * 20},${y1 + uy * 20} L${x2 - ux * 22},${y2 - uy * 22}`, flat = y1 === y2, left = (x1 + x2) / 2 < 200;
        return `<g class="map${walk.includes(n) ? ' hot' : ''}" role="button" tabindex="0" aria-pressed="${walk.includes(n)}" aria-label="arrow ${n} from ${from} to ${to}" data-arrow="${n}"><path class="hit" d="${d}"/><path d="${d}" marker-end="url(#mh)"/><text x="${(x1 + x2) / 2 + (flat ? 0 : left ? -22 : 22)}" y="${(y1 + y2) / 2 + (flat ? -11 : 14)}">${n}</text></g>`;
      }).join('');
      const dots = Object.entries(pos).map(([n, [x, y]]) => `<g class="dot"><circle cx="${x}" cy="${y}" r="17"/><text x="${x}" y="${y + 5}">${n}</text></g>`).join('');
      let msg = `Take a walk of two steps in ${cat}: click the arrow you walk first.`;
      if (walk.length === 1) msg = `First step: ${walk[0]}, from ${C.get(walk[0]).from} to ${C.get(walk[0]).to}. Now click a second arrow.`;
      if (walk.length === 2) {
        const [a, b] = walk.map(C.get), r = C.comp(b.name, a.name);
        msg = r ? `${verdict(true, `First ${a.name}, then ${b.name}: this walk goes ${a.from} → ${a.to} → ${b.to}. It is written <b>${b.name} ∘ ${a.name} = ${r}</b>.`)} ${op ? 'In the original the same three arrows satisfy g ∘ f = h, with f and g the other way round.' : 'Now switch to the opposite and try to walk along the reversed arrows.'}`
          : verdict(false, `${b.name} cannot follow ${a.name}: ${a.name} ends at ${a.to}, and ${b.name} starts at ${b.from}. Click an arrow to start again.`);
      }
      const table = `<div class="table"><table class="grid-table"><tr><th>row ∘ column</th>${C.arrows.map(a => `<th scope="col">${a.name}</th>`).join('')}</tr>${C.arrows.map(g => `<tr><th scope="row">${g.name}</th>${C.arrows.map(f => `<td class="${walk.length === 2 && f.name === walk[0] && g.name === walk[1] ? 'hot' : ''}">${C.comp(g.name, f.name) ?? '·'}</td>`).join('')}</tr>`).join('')}</table></div>`;
      return `<h4>Turn all the arrows around</h4>
<p>This category has three objects A, B, C and three arrows besides the identities, with h = g ∘ f. Switch between it and its opposite.</p>
<div class="bar">${button('Original', !op, 'data-act="c"')}${button('Opposite', op, 'data-act="op"')}</div>
<svg viewBox="0 0 400 185" style="max-width:440px;margin:auto">${marker}${lines}${dots}</svg>
<p aria-live="polite">${msg}</p>${table}
<ul class="checks"><li>Initial object of ${cat}: <b>${list(s.initial)}</b>. Terminal object of ${cat}: <b>${list(s.terminal)}</b>. ${op ? 'They have changed places, although nobody touched the objects.' : ''}</li>
<li>${op ? 'Compare the tables: this one is the original table mirrored in its diagonal, with ᵒᵖ added to the names. Rows have become columns.' : 'A dot in the table means that the two arrows do not compose.'}</li></ul>`;
    }, d => {
      if (d.act) { op = d.act === 'op'; walk = []; } else if (d.arrow) walk = walk.length === 1 ? [walk[0], d.arrow] : [d.arrow]; else return false;
    });
  });

  // The grid A × B, with whatever `cell` puts in each square.
  const grid = cell => `<div class="table"><table class="grid-table"><tr><th></th>${L.A.map(a => `<th scope="col">p = ${a}</th>`).join('')}</tr>${L.B.map((b, j) => `<tr><th scope="row">q = ${b}</th>${L.A.map((_, i) => cell(i, j)).join('')}</tr>`).join('')}</table></div>`;

  U.register('x4_2-mediator', root => {
    let which = 'All pairs', X = [[0, 0], [2, 1], [0, 0]], m = [null, null, null], sel = 0, told = false;
    const x = i => 'x' + sub(i + 1);
    mount(root, () => {
      const { points: C, about } = L.TARGETS[which], n = L.mediators(X, C), total = C.length ** X.length, done = X.length > 0 && !m.includes(null);
      const ok = X.map(([a, b], i) => m[i] !== null && C[m[i]][1] === a && C[m[i]][2] === b);
      const need = X[sel];
      const square = (a, b) => {
        const here = L.over(C, a, b);
        const tokens = here.map(c => { const who = X.flatMap((_, i) => (m[i] === c ? [x(i)] : [])); return `<button data-act="m:${c}" aria-label="send ${need ? x(sel) : 'the point'} to ${C[c][0]}" style="width:auto;height:auto;min-height:1.9rem;padding:.2rem .4rem;margin:.1rem"${need ? '' : ' disabled'}>${C[c][0]}${who.length ? ` ← ${who.join(', ')}` : ''}</button>`; }).join(' ');
        return `<td class="${need && need[0] === a && need[1] === b ? 'hot' : here.length ? '' : 'clash'}">${tokens || 'empty'}</td>`;
      };
      const cell = (i, k, have, want) => m[i] === null ? '<td>?</td>' : `<td class="${have === want ? '' : 'clash'}">${k[have]} ${have === want ? '<span class="ok">✓</span>' : `<span class="no">✗ needs ${k[want]}</span>`}</td>`;
      const rows = X.map(([a, b], i) => `<tr><td>${button(x(i), i === sel, `data-act="sel:${i}"`)}</td><td>${button(L.A[a], null, `data-act="p:${i}" aria-label="p′ of ${x(i)} is ${L.A[a]}. Change it"`)}</td><td>${button(L.B[b], null, `data-act="q:${i}" aria-label="q′ of ${x(i)} is ${L.B[b]}. Change it"`)}</td><td>${m[i] === null ? '?' : C[m[i]][0]}</td>${m[i] === null ? '<td>?</td><td>?</td>' : cell(i, L.A, C[m[i]][1], a) + cell(i, L.B, C[m[i]][2], b)}</tr>`).join('');
      const stuck = X.flatMap(([a, b], i) => (L.over(C, a, b).length ? [] : [i])), free = X.flatMap(([a, b], i) => (L.over(C, a, b).length > 1 ? [i] : []));
      const count = `Of the ${total} functions X → C, <b>${n}</b> ${n === 1 ? 'makes' : 'make'} both triangles commute.`;
      let verdictText;
      if (!X.length) verdictText = verdict(true, 'X is empty. There is exactly one function out of it, the empty one, and both triangles commute because there is no point at which they could fail. So the empty pretender has exactly one mediating arrow, whatever C is.');
      else if (stuck.length) verdictText = verdict(false, `${count} There is no point of C where ${x(stuck[0])} could go: it needs p = ${L.A[X[stuck[0]][0]]} and q = ${L.B[X[stuck[0]][1]]}, and that square is empty. <b>Existence fails</b>, so C is not a product. C is too small.${free.length ? ` It is also too big, because ${x(free[0])} has several places to choose from.` : ''}`);
      else if (free.length) verdictText = verdict(false, `${count} ${x(free[0])} has ${L.over(C, ...X[free[0]]).length} points to choose from, and p and q cannot tell them apart. <b>Uniqueness fails</b>, so C is not a product. C is too big.`);
      else verdictText = verdict(true, `${count} Every point of X has exactly one place to go. This pretender is served. A product must serve <em>every</em> pretender in this way${L.CELLS.every(([a, b]) => L.over(C, a, b).length === 1) ? ', and this C does, because each square holds exactly one point.' : '. This C does not: change p′ or q′ until some point of X needs a square that is empty or crowded.'}`);
      if (X.length && !done && !told) verdictText = 'When you have found an m, or think that there is none, press “Count every m”.';
      const progress = !X.length ? '' : done && ok.every(Boolean) ? '<p><b class="ok">You found a mediating arrow.</b> p ∘ m = p′ and q ∘ m = q′ at every point.</p>'
        : done ? '<p><b class="no">This m does not work:</b> at the points marked ✗, going through C gives a different answer from going directly.</p>'
        : `<p>Still to place: ${list(m.flatMap((c, i) => (c === null ? [x(i)] : [])))}. The square that ${x(sel)} needs is highlighted.</p>`;
      return `<h4>Find the mediating arrow</h4>
<p>A = {1, 2, 3} and B = {T, F}. You are the pretender: X (the board’s c′) is your set, and p′ and q′ are your projections (click a value to change it). C is the candidate being tested. Build m : X → C: select a point of X, then click the point of C it should go to.</p>
<div class="bar"><span>Candidate C:</span>${Object.keys(L.TARGETS).map(k => button(k, k === which, `data-act="load:${k}"`)).join('')}</div>
<p>${about} Each point c of C lies in the square given by p(c) and q(c).</p>
${grid(square)}
<div class="table"><table><tr><th>x</th><th>p′(x)</th><th>q′(x)</th><th>m(x)</th><th>p(m(x))</th><th>q(m(x))</th></tr>${rows}</table></div>
<div class="bar">${button('Add a point to X', null, `data-act="add"${X.length > 3 ? ' disabled' : ''}`)}${button('Remove one', null, `data-act="drop"${X.length ? '' : ' disabled'}`)}${button('Count every m', null, `data-act="tell"${told || done || !X.length ? ' disabled' : ''}`)}</div>
<div aria-live="polite">${progress}<p>${verdictText}</p></div>`;
    }, d => {
      const [k, v] = [d.act.split(':')[0], d.act.slice(d.act.indexOf(':') + 1)], i = +v;
      if (k === 'tell') { told = true; return; }
      if (k === 'load' || k === 'p' || k === 'q' || k === 'add' || k === 'drop') told = false;
      if (k === 'load') { which = v; m = m.map(() => null); sel = 0; }
      else if (k === 'sel') sel = i;
      else if (k === 'p') { X[i][0] = (X[i][0] + 1) % 3; sel = i; }
      else if (k === 'q') { X[i][1] = 1 - X[i][1]; sel = i; }
      else if (k === 'add') { X.push([1, 1]); m.push(null); sel = X.length - 1; }
      else if (k === 'drop') { X.pop(); m.pop(); sel = Math.max(0, Math.min(sel, X.length - 1)); }
      else if (k === 'm') { m[sel] = i; const next = m.indexOf(null); if (next >= 0) sel = next; }
    });
  });

  U.register('x4_2-build', root => {
    const presets = { 'Start empty': [0, 0, 0, 0, 0, 0], 'Too small': [1, 0, 1, 0, 1, 0], 'Too big': [2, 2, 2, 2, 2, 2], 'Both flaws': [2, 0, 1, 1, 2, 0] };
    let counts = [...presets['Both flaws']], which = 'Both flaws';
    mount(root, () => {
      const size = counts.reduce((a, b) => a + b, 0), at = f => L.CELLS.flatMap((c, i) => (f(counts[i]) ? [pairName(...c)] : [])), empty = at(n => n === 0), crowded = at(n => n > 1);
      const square = (a, b) => { const i = L.cellOf(a, b), n = counts[i]; return `<td class="${n === 1 ? '' : 'clash'}"><div aria-hidden="true" style="min-height:1.4rem">${'●'.repeat(n) || 'empty'}</div><span style="white-space:nowrap"><button data-act="dec:${i}" aria-label="remove a point over ${pairName(a, b)}, now ${n}"${n ? '' : ' disabled'}>−</button> <button data-act="inc:${i}" aria-label="add a point over ${pairName(a, b)}, now ${n}"${n < 3 ? '' : ' disabled'}>+</button></span></td>`; };
      const rows = [0, 1, 2, 3].map(n => { const s = L.survey(counts, n); return `<tr><td>${n}</td><td>${s.total}</td><td class="${s.none ? 'clash' : ''}">${s.none}</td><td>${s.one}</td><td class="${s.many ? 'clash' : ''}">${s.many}</td></tr>`; }).join('');
      const product = !empty.length && !crowded.length;
      return `<h4>Build a product by hand</h4>
<p>Again A = {1, 2, 3} and B = {T, F}. This time you build C. Put a point into a square to give it that value of p and q. Can you make a C that serves every pretender in exactly one way?</p>
<div class="bar">${Object.keys(presets).map(k => button(k, k === which, `data-act="load:${k}"`)).join('')}</div>
${grid(square)}
<ul class="checks" aria-live="polite">
<li>${verdict(!empty.length, empty.length ? `Existence fails. A one-point pretender with values ${empty[0]} has nowhere to go.${empty.length > 1 ? ` (Empty squares: ${empty.length}.)` : ''}` : 'Existence holds: every combination of values occurs somewhere in C.')}</li>
<li>${verdict(!crowded.length, crowded.length ? `Uniqueness fails. A one-point pretender with values ${crowded[0]} has several places to go, and p and q cannot tell them apart.${crowded.length > 1 ? ` (Crowded squares: ${crowded.length}.)` : ''}` : 'Uniqueness holds: no two points of C have the same values of p and q.')}</li>
<li>${product ? `<b class="ok">C is a product of A and B.</b> It has exactly ${size} points, one for each pair. What the points are called does not matter.` : `<b>C is not a product.</b> It has ${size} ${size === 1 ? 'point' : 'points'}${size === 6 ? ', the same number as A × B. So the right size is not enough: the projections matter' : ''}.`}</li></ul>
<div class="table"><table><tr><th>Points in the pretender</th><th>Number of pretenders</th><th>with no m</th><th>with exactly one m</th><th>with several m</th></tr>${rows}</table></div>
<p>A pretender with n points is a choice of one of the six squares for each point, so there are 6ⁿ of them. ${product ? 'All of them have exactly one m.' : 'For a product, the columns “with no m” and “with several m” must be 0 in every row.'}</p>`;
    }, d => {
      const [k, v] = d.act.split(':');
      if (k === 'load') { counts = [...presets[v]]; which = v; return; }
      counts[+v] += k === 'inc' ? 1 : -1; which = null;
    });
  });

  U.register('x4_2-order', root => {
    let k = 1, ab = [...L.ORDERS[1].start], active = 0;
    const draw = mount(root, () => {
      const o = L.ORDERS[k], O = L.order(o), [a, b] = ab, cs = O.candidates(a, b), ps = O.products(a, b), nm = i => o.names[i];
      const xs = o.pos.map(p => p[0]), ys = o.pos.map(p => p[1]), at = i => [150 + o.pos[i][0] * 95, 34 + o.pos[i][1] * 72], H = 68 + Math.max(...ys) * 72;
      const edges = o.covers.map(([i, j]) => { const [x1, y1] = at(i), [x2, y2] = at(j), l = Math.hypot(x2 - x1, y2 - y1), ux = (x2 - x1) / l, uy = (y2 - y1) / l; return `<g class="map"><path d="M${x1 + ux * 20},${y1 + uy * 20} L${x2 - ux * 22},${y2 - uy * 22}" marker-end="url(#mh)"/></g>`; }).join('');
      const dots = o.names.map((n, i) => {
        const [x, y] = at(i), role = [i === a ? 'A' : '', i === b ? 'B' : ''].filter(Boolean).join(' = '), best = ps.includes(i), cand = cs.includes(i);
        const style = best ? 'stroke:var(--good);stroke-width:5' : cand ? 'stroke:var(--cat);stroke-width:3' : '';
        return `<g class="dot${role ? ' sel' : ''}" role="button" tabindex="0" aria-pressed="${!!role}" aria-label="${n}${role ? `, chosen as ${role}` : ''}${best ? ', the product' : cand ? ', a candidate' : ''}" data-dot="${i}"><circle cx="${x}" cy="${y}" r="17" style="${style}"/><text x="${x}" y="${y + 4.5}">${n}</text>${role ? `<text x="${x + 23}" y="${y - 9}" text-anchor="start" style="fill:var(--ink);text-anchor:start;font-weight:700">${role}</text>` : ''}</g>`;
      }).join('');
      const losers = cs.filter(c => !ps.includes(c)).map(c => { const d = cs.find(e => !O.le(e, c)); return `<li>${verdict(false, `${nm(c)} is a candidate, but so is ${nm(d)}, and there is no arrow ${nm(d)} → ${nm(c)}. So ${nm(c)} does not serve ${nm(d)}.`)}</li>`; }).join('');
      return `<h4>Products without pairs</h4>
<p>Each picture is an order, seen as a category: there is one arrow from every object to itself, and one to each object above it that you can reach along the drawn arrows. Choose A and B.</p>
<div class="bar"><label>Order: <select>${L.ORDERS.map((q, i) => `<option value="${i}"${i === k ? ' selected' : ''}>${q.name}</option>`).join('')}</select></label></div>
<div class="bar">${button('Choose A', active === 0, 'data-act="0"')}${button('Choose B', active === 1, 'data-act="1"')}</div>
<svg viewBox="0 0 300 ${H}" style="max-width:380px;margin:auto">${marker}${edges}${dots}</svg>
<ul class="checks" aria-live="polite"><li>A = ${nm(a)}, B = ${nm(b)}. ${cs.length ? `Candidates, with an arrow to A and an arrow to B: <b>${list(cs.map(nm))}</b> (${ps.length ? 'thick border; the product in green' : 'thick border'}).` : '<b>There is no candidate</b>, because no object has arrows to both.'}</li>${losers}
<li>${ps.length ? verdict(true, `<b>The product of ${nm(a)} and ${nm(b)} is ${nm(ps[0])}.</b> Every candidate has an arrow to it.`) : verdict(false, `<b>${nm(a)} and ${nm(b)} have no product.</b>${a !== b && cs.length > 1 ? ' No candidate is better than all the others.' : ''}`)}</li></ul>
<p>${o.note}</p>`;
    }, d => { if (d.act) active = +d.act; else if (d.dot) { ab[active] = +d.dot; active = 1 - active; } else return false; });
    root.addEventListener('change', e => { k = +e.target.value; ab = [...L.ORDERS[k].start]; active = 0; draw(); root.querySelector('select').focus(); });
  });
})();
