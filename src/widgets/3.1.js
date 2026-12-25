// Lecture 3.1: free categories, orders, monoids. CatsLogic3_1 is pure and tested in test/3.1.test.mjs.
window.CatsLogic3_1 = (() => {
  const range = n => Array.from({ length: n }, (_, i) => i);

  // A graph has nodes 0..n-1 and edges [from, to]. A path lists edge indices in walking order.
  // Everything of length <= max, shortest first.
  const paths = (n, edges, max) => {
    let layer = range(n).map(a => ({ from: a, to: a, walk: [] }));
    const all = [...layer];
    for (let k = 0; k < max && layer.length; k++) {
      layer = layer.flatMap(p => edges.flatMap(([u, v], i) => (u === p.to ? [{ from: p.from, to: v, walk: [...p.walk, i] }] : [])));
      all.push(...layer);
    }
    return all;
  };
  // Reflexive-transitive closure of a relation given as a list of pairs, as a matrix.
  const reach = (n, pairs) => {
    const r = range(n).map(a => range(n).map(b => a === b));
    for (const [a, b] of pairs) r[a][b] = true;
    for (const k of range(n)) for (const a of range(n)) for (const b of range(n)) if (r[a][k] && r[k][b]) r[a][b] = true;
    return r;
  };
  // An edge that can be walked back to its start lies on a cycle.
  const cycleEdge = (n, edges) => { const r = reach(n, edges); return edges.findIndex(([u, v]) => r[v][u]); };
  const endless = (n, edges) => {
    const r = reach(n, edges), on = range(n).filter(k => edges.some(([u, v]) => u === k && r[v][k]));
    return range(n).map(a => range(n).map(b => on.some(k => r[a][k] && r[k][b])));
  };

  const order = (n, pairs) => {
    const has = (a, b) => pairs.some(p => p[0] === a && p[1] === b);
    const irreflexive = range(n).filter(a => !has(a, a)), gaps = [], loops = [], incomparable = [];
    for (const [a, b] of pairs) for (const c of range(n)) if (has(b, c) && !has(a, c)) gaps.push([a, b, c]);
    for (const a of range(n)) for (const b of range(n)) if (a < b) {
      if (has(a, b) && has(b, a)) loops.push([a, b]);
      if (!has(a, b) && !has(b, a)) incomparable.push([a, b]);
    }
    const pre = !irreflexive.length && !gaps.length;
    return { irreflexive, gaps, loops, incomparable, preorder: pre, partial: pre && !loops.length, total: pre && !loops.length && !incomparable.length };
  };
  const closure = (n, pairs) => { const r = reach(n, pairs); return range(n).flatMap(a => range(n).filter(b => r[a][b]).map(b => [a, b])); };
  // Merge a and b whenever each is below the other. Expects a preorder.
  const merge = (n, pairs) => {
    const has = (a, b) => pairs.some(p => p[0] === a && p[1] === b), classes = [];
    for (const a of range(n)) { const c = classes.find(c => has(c[0], a) && has(a, c[0])); c ? c.push(a) : classes.push([a]); }
    return { classes, pairs: classes.flatMap((c, i) => classes.flatMap((d, j) => (has(c[0], d[0]) ? [[i, j]] : []))) };
  };

  // t[g][f] is the product g·f.
  const monoid = t => {
    const all = range(t.length), left = all.filter(e => all.every(x => t[e][x] === x)), right = all.filter(e => all.every(x => t[x][e] === x));
    const unit = left.find(e => right.includes(e)) ?? null, clashes = [];
    for (const a of all) for (const b of all) for (const c of all) if (t[t[a][b]][c] !== t[a][t[b][c]]) clashes.push([a, b, c]);
    return { left, right, unit, clashes, isMonoid: unit !== null && !clashes.length,
      asymmetric: all.flatMap(a => all.filter(b => a < b && t[a][b] !== t[b][a]).map(b => [a, b])),
      inverse: unit === null ? all.map(() => null) : all.map(a => all.find(b => t[a][b] === unit && t[b][a] === unit) ?? null) };
  };
  const countMonoids = n => {
    let count = 0;
    for (let code = 0; code < n ** (n * n); code++) {
      let c = code;
      const t = range(n).map(() => range(n).map(() => { const v = c % n; c = (c - v) / n; return v; }));
      if (monoid(t).isMonoid) count++;
    }
    return count;
  };
  return { range, paths, reach, cycleEdge, endless, order, closure, merge, monoid, countMonoids };
})();

(() => {
  if (!window.CatsUI) return;
  const L = window.CatsLogic3_1, { list, verdict, button, mount, register } = window.CatsUI;
  const HEAD = '<defs><marker id="mh31" viewBox="0 0 10 10" refX="8" refY="5" markerWidth="8" markerHeight="8" markerUnits="userSpaceOnUse" orient="auto"><path d="M1,1 L9,5 L1,9" fill="none" stroke="context-stroke" stroke-width="1.5"/></marker></defs>';
  const plural = (n, word) => `${n} ${word}${n === 1 ? '' : 's'}`;
  const fix = v => v.toFixed(1);

  // An arrow between two points, bent to its own left. Returns path data and a place for a label.
  function bow(p, q, bend, r = 17, label = '') {
    const dx = q[0] - p[0], dy = q[1] - p[1], l = Math.hypot(dx, dy), nx = dy / l, ny = -dx / l;
    const c = [(p[0] + q[0]) / 2 + nx * bend * 2, (p[1] + q[1]) / 2 + ny * bend * 2];
    const cut = (o, d) => { const m = Math.hypot(c[0] - o[0], c[1] - o[1]); return `${fix(o[0] + (c[0] - o[0]) / m * d)},${fix(o[1] + (c[1] - o[1]) / m * d)}`; };
    return { d: `M${cut(p, r + 1)} Q${fix(c[0])},${fix(c[1])} ${cut(q, r + 3)}`, at: [(p[0] + q[0]) / 2 + nx * (bend + 13 + (label.length - 1) * 4), (p[1] + q[1]) / 2 + ny * (bend + 13)] };
  }
  function loop(p, angle, size, spread = .5) {
    const pt = (r, a) => `${fix(p[0] + r * Math.cos(angle + a))},${fix(p[1] + r * Math.sin(angle + a))}`;
    return { d: `M${pt(18, -spread)} C${pt(size, -spread * 1.1)} ${pt(size, spread * 1.1)} ${pt(20, spread)}`, at: [p[0] + (size * .8 + 9) * Math.cos(angle), p[1] + (size * .8 + 9) * Math.sin(angle)] };
  }
  const arrow = (g, label, cls, attrs = '') => `<g class="map ${cls}" ${attrs}>${attrs ? `<path class="hit" d="${g.d}"/>` : ''}<path d="${g.d}" marker-end="url(#mh31)"/>${label ? `<text x="${fix(g.at[0])}" y="${fix(g.at[1] + 5)}">${label}</text>` : ''}</g>`;
  const point = (p, label, cls = '', attrs = '') => `<g class="dot ${cls}" ${attrs}><circle cx="${p[0]}" cy="${p[1]}" r="17"/><text x="${p[0]}" y="${p[1] + 4.5}">${label}</text></g>`;

  register('x3_1-free', root => {
    const NODES = ['A', 'B', 'C', 'D'], POS = [[90, 80], [290, 80], [290, 240], [90, 240]], OUT = [-3, -1, 1, 3].map(k => k * Math.PI / 4), LETTERS = 'fghkmn', DEEP = 5;
    const presets = {
      'Chain': [[0, 1], [1, 2], [2, 3]], 'Triangle': [[0, 1], [1, 2], [0, 2]], 'Square': [[0, 1], [1, 2], [0, 3], [3, 2]],
      'Two side by side': [[0, 1], [0, 1]], 'One loop': [[0, 0]], 'There and back': [[0, 1], [1, 0]], 'No edges': [],
    };
    let edges, names, round, cell, walk, sel, which, blunt;
    const load = n => { which = n; edges = structuredClone(presets[n]); names = n === 'Triangle' ? ['f', 'g', 'k'] : edges.map((_, i) => LETTERS[i]); reset(); };
    const reset = () => { round = 0; cell = null; walk = null; sel = null; blunt = false; };
    load('Triangle');
    const nameOf = p => (p.walk.length ? [...p.walk].reverse().map(i => names[i]).join(' ∘ ') : `id<sub>${NODES[p.from]}</sub>`);
    const size = p => p.walk.length;

    mount(root, () => {
      const cyc = L.cycleEdge(4, edges), forever = L.endless(4, edges);
      const every = L.paths(4, edges, DEEP), longest = Math.max(...every.map(size)), last = Math.max(1, cyc < 0 ? longest : DEEP);
      const now = round === 0 ? every.filter(p => size(p) === 1) : every.filter(p => size(p) <= round);
      const fresh = round === 0 ? [] : round === 1 ? every.filter(p => !size(p)) : every.filter(p => size(p) === round);
      const done = round > 0 && cyc < 0 && round >= last, stopped = cyc >= 0 && round >= DEEP;
      const homs = NODES.map((_, a) => NODES.map((_, b) => now.filter(p => p.from === a && p.to === b)));
      const parallel = {};
      edges.forEach(([u, v], i) => { (parallel[u === v ? u : [Math.min(u, v), Math.max(u, v)]] ??= []).push(i); });
      const pic = edges.map(([u, v], i) => {
        const mates = parallel[u === v ? u : [Math.min(u, v), Math.max(u, v)]], k = mates.indexOf(i);
        const steps = walk ? walk.walk.flatMap((e, s) => (e === i ? [s + 1] : [])) : [], label = names[i] + (steps.length ? ` (${steps.join(', ')})` : '');
        const g = u === v ? loop(POS[u], OUT[u] + (k - (mates.length - 1) / 2) * .95, 72, .36)
          : bow(POS[u], POS[v], (mates.length === 1 ? 0 : (k - (mates.length - 1) / 2) * 30) * (u < v ? 1 : -1) + (mates.length === 1 ? 0 : .01), 17, label);
        return arrow(g, label, steps.length ? 'hot' : '', `role="button" tabindex="0" aria-label="remove edge ${names[i]} from ${NODES[u]} to ${NODES[v]}" data-arrow="${i}"`);
      }).join('');
      const dots = NODES.map((n, i) => point(POS[i], n, `${sel === i ? 'sel' : ''}${walk && !walk.walk.length && walk.from === i ? ' sel' : ''}`, `role="button" tabindex="0" aria-pressed="${sel === i}" aria-label="node ${n}" data-dot="${i}"`)).join('');
      const table = `<div class="table"><table class="grid-table"><tr><th>from \\ to</th>${NODES.map(n => `<th scope="col">${n}</th>`).join('')}</tr>${homs.map((row, a) => `<tr><th scope="row">${NODES[a]}</th>${row.map((h, b) => `<td class="${cell === `${a},${b}` ? 'hot' : ''}">${button(blunt ? (h.length ? '●' : '') : h.length || '·', cell === `${a},${b}`, `data-cell="${a},${b}" aria-label="from ${NODES[a]} to ${NODES[b]}: ${blunt ? (h.length ? 'yes' : 'no') : h.length}"`)}</td>`).join('')}</tr>`).join('')}</table></div>`;
      const text = round === 0
        ? `<b>Just the graph:</b> ${plural(edges.length, 'edge')}, no identities, no composites. It is not a category yet. The first thing to add is an identity for every node.`
        : `<b>${round === 1 ? 'Identities added' : `Paths of ${round} edges added`}:</b> ${fresh.length} new, ${now.length} arrows so far. ${done
          ? `Nothing is left to add: every composite is already here. This is the free category on the graph, with ${plural(now.length, 'arrow')}.`
          : stopped ? `The widget stops here, but the construction does not: you can go around the cycle through ${names[cyc]} once more each time, and every round trip is a new arrow. The free category is infinite.`
          : `Some paths of ${plural(round + 1, 'edge')} are still missing.`}`;
      const thick = homs.flatMap((row, a) => row.flatMap((h, b) => (h.length > 1 ? [[a, b, h]] : [])));
      let detail = 'Click a cell to see the arrows in that hom-set.';
      if (cell) {
        const [a, b] = cell.split(',').map(Number), h = homs[a][b], more = !done && forever[a][b];
        const label = round ? `Hom(${NODES[a]}, ${NODES[b]})` : `Edges from ${NODES[a]} to ${NODES[b]}`;
        detail = blunt ? (h.length ? `There is a way from ${NODES[a]} to ${NODES[b]}, so ${NODES[a]} ≤ ${NODES[b]}. Which way, and how many, is forgotten.` : `There is no way from ${NODES[a]} to ${NODES[b]}, so ${NODES[a]} ≤ ${NODES[b]} is false.`)
          : h.length ? `${label}${round && !done ? ' so far' : ''}: ${plural(h.length, round ? 'arrow' : 'edge')}. ${round ? 'Click one to see its path (the numbers give the order of the steps).' : ''}</p><div class="bar">${h.slice(0, 12).map((p, i) => button(nameOf(p), walk === null ? false : walk.from === p.from && walk.walk.join() === p.walk.join(), `data-act="path:${i}"`)).join('')}${h.length > 12 ? `and ${h.length - 12} more` : ''}</div><p>${more ? `Hom(${NODES[a]}, ${NODES[b]}) is infinite in the free category.` : ''}`
          : round ? `${label} is empty${done || stopped ? '' : ' so far'}.` : `There is no edge from ${NODES[a]} to ${NODES[b]}${a === b ? '. The identity is still missing' : ''}.`;
      }
      const verdictText = !(done || stopped) ? '' : blunt
        ? `<p>You now see only <em>whether</em> there is a path. This is a relation on the nodes, reflexive and transitive: the reachability preorder.${edges.length ? '' : ' With no edges, each node is related only to itself.'}</p>`
        : `<p>${verdict(!thick.length, thick.length ? `Not thin: for example, there are ${forever[thick[0][0]][thick[0][1]] ? 'infinitely many' : thick[0][2].length} arrows from ${NODES[thick[0][0]]} to ${NODES[thick[0][1]]}. The free category knows more than “is there a path?”.` : 'Thin: at most one arrow in every hom-set. This free category is a preorder.')}</p>`;
      return `<h4>From a graph to a category</h4>
<p>Build a graph: click a node, then the node the edge should go to (the same node again makes a loop). Click an edge to remove it. Then add the missing arrows step by step.</p>
<div class="bar">${Object.keys(presets).map(n => button(n, n === which, `data-act="load:${n}"`)).join('')}</div>
<div class="cols"><div><svg viewBox="0 0 380 320">${HEAD}${pic}${dots}</svg></div><div><b>${round ? 'Arrows' : 'Edges'} by source and target</b>${table}</div></div>
<div class="bar">${button(round === 0 ? 'Add identities' : done ? 'Nothing left to add' : stopped ? 'It never ends' : `Add paths of ${round + 1} edges`, null, `data-act="next"${done || stopped ? ' aria-disabled="true"' : ''}`)}${button('Back to the graph', null, 'data-act="reset"')}${done || stopped ? button('Forget which path, keep yes or no', blunt, 'data-act="blunt"') : ''}</div>
<div aria-live="polite">${sel === null ? '' : `<p>New edge from ${NODES[sel]} to…</p>`}${edges.length >= LETTERS.length ? '<p>That is the maximum number of edges here. Remove one to add another.</p>' : ''}<p>${text}</p>${verdictText}<p>${detail}</p></div>`;
    }, d => {
      if (d.act?.startsWith('load:')) return load(d.act.slice(5));
      if (d.act === 'reset') return reset();
      if (d.act === 'blunt') { blunt = !blunt; walk = null; return; }
      if (d.act === 'next') {
        const cyc = L.cycleEdge(4, edges), last = Math.max(1, ...L.paths(4, edges, DEEP).map(size));
        if (round >= (cyc < 0 ? last : DEEP)) return false;
        round++; walk = null; return;
      }
      if (d.act?.startsWith('path:')) {
        const [a, b] = cell.split(',').map(Number), all = L.paths(4, edges, round || 1).filter(p => (round || size(p)) && p.from === a && p.to === b), p = all[+d.act.slice(5)];
        walk = walk && walk.from === p.from && walk.walk.join() === p.walk.join() ? null : p; return;
      }
      if (d.cell) { cell = cell === d.cell ? null : d.cell; walk = null; return; }
      if (d.arrow) { edges.splice(+d.arrow, 1); names.splice(+d.arrow, 1); reset(); which = null; return; }
      const i = +d.dot;
      if (sel === null) { sel = i; return; }
      if (edges.length < LETTERS.length) { edges.push([sel, i]); names.push([...LETTERS].find(x => !names.includes(x))); reset(); which = null; }
      sel = null;
    });
  });

  register('x3_1-order', root => {
    const all4 = f => L.range(4).flatMap(a => L.range(4).filter(b => f(a, b)).map(b => [a, b]));
    const num = [1, 2, 3, 6], len = [1, 1, 2, 3];
    const presets = {
      'divides': [['1', '2', '3', '6'], all4((a, b) => num[b] % num[a] === 0), 'x R y means: x divides y.'],
      '≤': [['1', '2', '3', '4'], all4((a, b) => a <= b), 'x R y means: x ≤ y.'],
      '<': [['1', '2', '3', '4'], all4((a, b) => a < b), 'x R y means: x < y.'],
      'no longer than': [['a', 'b', 'cc', 'ddd'], all4((a, b) => len[a] <= len[b]), 'x R y means: string x is no longer than string y.'],
      'friends': [['Ana', 'Ben', 'Cy', 'Dee'], [[0, 1], [1, 0], [1, 2], [2, 1]], 'x R y means: x is a friend of y.'],
      'equality': [['a', 'b', 'c', 'd'], all4((a, b) => a === b), 'x R y means: x = y.'],
    };
    let items, pairs, which, note;
    const load = n => { which = n; [items, pairs] = structuredClone(presets[n].slice(0, 2)); note = presets[n][2]; };
    load('divides');
    mount(root, () => {
      const n = items.length, r = L.order(n, pairs), R = 105, C = [180, 150];
      const pos = items.map((_, i) => { const a = Math.PI / 2 + (i * 2 * Math.PI) / n; return n === 1 ? C : [C[0] + R * 1.25 * Math.cos(a), C[1] + R * Math.sin(a)].map(Math.round); });
      const inLoop = (a, b) => r.loops.some(([x, y]) => (x === a && y === b) || (x === b && y === a));
      const pic = pairs.filter(([a, b]) => a !== b).map(([a, b]) => arrow(bow(pos[a], pos[b], inLoop(a, b) ? 9 : 0, 18), '', inLoop(a, b) ? 'bad' : 'b')).join('')
        + items.map((t, i) => point(pos[i], t, r.irreflexive.includes(i) ? 'halo' : '')).join('');
      const has = (a, b) => pairs.some(p => p[0] === a && p[1] === b);
      const grid = `<div class="table"><table class="grid-table"><tr><th>x \\ y</th>${items.map(b => `<th scope="col">${b}</th>`).join('')}</tr>${items.map((a, i) => `<tr><th scope="row">${a}</th>${items.map((b, j) => `<td>${button(has(i, j) ? '●' : '', has(i, j), `data-cell="${i},${j}" aria-label="${a} R ${b}"`)}</td>`).join('')}</tr>`).join('')}</table></div>`;
      const gap = r.gaps[0]?.map(i => items[i]), lp = r.loops[0]?.map(i => items[i]), inc = r.incomparable[0]?.map(i => items[i]);
      const kind = !r.preorder ? 'Not a preorder, so not an order of any kind, and not a category.'
        : r.total ? 'A total order. (So it is also a partial order and a preorder.)'
        : r.partial ? 'A partial order that is not total.'
        : r.incomparable.length ? 'A preorder that is not a partial order.' : 'A preorder that is not a partial order, although everything is comparable. (“Total” in “total order” is added on top of “partial order”, so this is not a total order.)';
      return `<h4>Order lab: what kind of order is it?</h4>
<p>Click cells: a filled cell in row x and column y means x R y, and draws an arrow x → y. An arrow from a point to itself is not drawn; a dashed red circle marks a point where it is <em>missing</em>.</p>
<div class="bar">${Object.keys(presets).map(k => button(k, k === which, `data-act="load:${k}"`)).join('')}</div>
<p>${note}</p>
<div class="cols"><div><svg viewBox="0 0 360 300" role="img" aria-label="Picture of the relation">${HEAD}${pic}</svg></div><div>${grid}</div></div>
<div class="bar">${button('Add only what a category needs', null, 'data-act="close"')}${button('Merge elements that loop', null, 'data-act="merge"')}</div>
<ul class="checks" aria-live="polite">
<li>${verdict(!r.irreflexive.length, r.irreflexive.length ? `Reflexive: no, ${items[r.irreflexive[0]]} is not related to itself. The identity arrow is missing.` : 'Reflexive: every element is related to itself. Identities exist.')}</li>
<li>${verdict(!r.gaps.length, gap ? `Transitive: no, ${gap[0]} → ${gap[1]} and ${gap[1]} → ${gap[2]}, but not ${gap[0]} → ${gap[2]}. A composite is missing.` : 'Transitive: every two arrows that can be composed have a composite.')}</li>
<li>${verdict(!r.loops.length, lp ? `Antisymmetric: no, ${lp[0]} and ${lp[1]} are related both ways (red) and yet different.` : 'Antisymmetric: no two different elements are related both ways.')}</li>
<li>${verdict(!r.incomparable.length, inc ? `Comparable: no, there is no arrow between ${inc[0]} and ${inc[1]} in either direction.` : 'Comparable: any two different elements are related in at least one direction.')}</li>
<li><b>${kind}</b>${r.preorder ? ` As a thin category it has ${plural(n, 'object')} and ${plural(pairs.length, 'arrow')}, one for each filled cell.` : ''}</li></ul>`;
    }, d => {
      if (d.act?.startsWith('load:')) return load(d.act.slice(5));
      const n = items.length, r = L.order(n, pairs);
      if (d.act === 'close') {
        const before = pairs.length;
        pairs = L.closure(n, pairs);
        note = pairs.length === before ? 'Nothing to add: this already is a preorder.' : `Added ${plural(pairs.length - before, 'pair')}, the fewest that make the relation reflexive and transitive. The result may mean something else than before.`;
        if (pairs.length !== before) which = null;
        return;
      }
      if (d.act === 'merge') {
        if (!r.preorder) { note = 'Merging needs a preorder. Only then is it certain that “related both ways” divides the elements into groups. Add the missing arrows first.'; return; }
        if (!r.loops.length) { note = 'Nothing to merge: no two different elements are related both ways.'; return; }
        const m = L.merge(n, pairs);
        items = m.classes.map(c => c.map(i => items[i]).join(',')); pairs = m.pairs; which = null;
        note = `Elements related both ways are now one point: ${m.classes.length} instead of ${n}. A preorder always becomes a partial order this way.`;
        return;
      }
      const [a, b] = d.cell.split(',').map(Number), i = pairs.findIndex(p => p[0] === a && p[1] === b);
      i < 0 ? pairs.push([a, b]) : pairs.splice(i, 1);
      which = null; note = 'Your own relation.';
    });
  });

  register('x3_1-monoid', root => {
    const make = f => L.range(3).map(g => L.range(3).map(x => f(g, x)));
    const presets = {
      'Add, modulo 3': [['0', '1', '2'], make((a, b) => (a + b) % 3), 'Clock arithmetic with three hours: 2 + 2 = 1.'],
      'Maximum': [['0', '1', '2'], make((a, b) => Math.max(a, b)), 'The larger of the two numbers.'],
      'First one set wins': [['–', 'a', 'b'], make((a, b) => a || b), '“–” means “not set”. The left one counts if it is set, otherwise the right one: like a user setting that overrides a default.'],
      'Subtract, modulo 3': [['0', '1', '2'], make((a, b) => (a - b + 3) % 3), 'Row minus column, on the same clock.'],
      'Rock, paper, scissors': [['R', 'P', 'S'], [[0, 1, 0], [1, 1, 2], [0, 2, 2]], 'The product of two hands is the winning hand.'],
    };
    let names, t, which, note, pick, total = null;
    const load = n => { which = n; [names, t, note] = structuredClone(presets[n]); pick = [1, 2]; };
    load('Add, modulo 3');
    mount(root, () => {
      const m = L.monoid(t), [g, f] = pick, gf = t[g][f], N = i => names[i], P = [190, 165];
      const loops = L.range(3).map(i => {
        const roles = [i === f && 'f', i === g && 'g', i === gf && 'g∘f'].filter(Boolean), l = loop(P, -Math.PI / 2 + i * 2 * Math.PI / 3, 118, .48);
        return arrow(l, `${N(i)}${i === m.unit ? ' = id' : ''}${roles.length ? ` (${roles.join(', ')})` : ''}`, i === gf ? 'hot' : '');
      }).join('');
      const table = `<div class="table"><table class="grid-table"><tr><th>g · f</th>${names.map((x, i) => `<th scope="col" class="${i === f ? 'hot' : ''}">${x}</th>`).join('')}</tr>${t.map((row, a) => `<tr><th scope="row" class="${a === g ? 'hot' : ''}">${N(a)}</th>${row.map((v, b) => `<td class="${a === g && b === f ? 'hot' : ''}">${button(N(v), a === g && b === f, `data-cell="${a},${b}" aria-label="${N(a)} times ${N(b)} is ${N(v)}"`)}</td>`).join('')}</tr>`).join('')}</table></div>`;
      const [a, b, c] = m.clashes[0] ?? [], stuck = m.inverse.flatMap((v, i) => (v === null ? [N(i)] : []));
      const unitText = m.unit !== null ? `Unit: ${N(m.unit)}. Its row and its column copy the headings. As an arrow, it is the identity.`
        : m.right.length ? `Unit: no. On the right there is: ${list(m.right.map(N))} (the column copies the headings). But no element is a unit on both sides.`
        : m.left.length ? `Unit: no. On the left there is: ${list(m.left.map(N))} (the row copies the headings). But no element is a unit on both sides.`
        : 'Unit: no element leaves all others unchanged. The object has no identity arrow.';
      return `<h4>One table, two readings</h4>
<p>Click a cell of the table to choose g (row) and f (column). The picture shows the same pair as arrows. You can also change the entry and see which laws survive.</p>
<div class="bar">${Object.keys(presets).map(k => button(k, k === which, `data-act="load:${k}"`)).join('')}</div>
<p>${note}</p>
<div class="cols"><div><b>As ${m.isMonoid ? 'a category' : 'arrows'}: one object, three arrows</b><svg viewBox="0 0 380 290" role="img" aria-label="One object with three loops, ${list(names)}">${HEAD}${loops}${point(P, '•')}</svg></div>
<div><b>As a set with an operation: {${list(names)}}</b>${table}<div class="bar"><span>Change ${N(g)} · ${N(f)} to</span>${names.map((x, i) => button(x, i === gf, `data-act="set:${i}"`)).join('')}</div></div></div>
<div aria-live="polite"><p>Elements: ${N(g)} · ${N(f)} = ${N(gf)}. Arrows: first ${N(f)}, then ${N(g)}, is the arrow ${N(gf)}.</p>
<ul class="checks"><li>${verdict(m.unit !== null, unitText)}</li>
<li>${verdict(!m.clashes.length, m.clashes.length ? `Associative: no. (${N(a)} · ${N(b)}) · ${N(c)} = ${N(t[a][b])} · ${N(c)} = ${N(t[t[a][b]][c])}, but ${N(a)} · (${N(b)} · ${N(c)}) = ${N(a)} · ${N(t[b][c])} = ${N(t[a][t[b][c]])}. This fails for ${m.clashes.length} of the 27 triples.` : 'Associative: all 27 triples give the same result for both ways of bracketing.')}</li>
<li><b>${m.isMonoid ? 'So this is a monoid, and the picture is a category with one object.' : 'So this is not a monoid, and the picture is not a category.'}</b></li></ul>
${m.isMonoid ? `<p>Not required, but worth knowing: ${m.asymmetric.length ? `the order matters (${N(m.asymmetric[0][0])} · ${N(m.asymmetric[0][1])} ≠ ${N(m.asymmetric[0][1])} · ${N(m.asymmetric[0][0])})` : 'the order does not matter (it is commutative)'}, and ${stuck.length ? `${list(stuck)} cannot be undone, so it is not a group.` : 'every element can be undone, so it is a group: every arrow is an isomorphism.'}</p>` : ''}
<div class="bar">${button('How many tables are monoids?', null, 'data-act="count"')}</div>${total === null ? '' : `<p>Three elements allow 3⁹ = 19683 tables, and ${total} of them are monoids. Most ways of filling a table break a law.</p>`}</div>`;
    }, d => {
      if (d.act === 'count') { total ??= L.countMonoids(3); return; }
      if (d.act?.startsWith('load:')) return load(d.act.slice(5));
      if (d.act?.startsWith('set:')) { t[pick[0]][pick[1]] = +d.act.slice(4); which = null; note = 'Your own table.'; return; }
      pick = d.cell.split(',').map(Number);
    });
  });
})();
