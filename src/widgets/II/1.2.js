// Lecture II 1.2. CatsLogic1_2 is pure and tested in test/II/1.2.test.mjs; the rest draws it.
window.CatsLogic1_2 = (() => {
  const { functions } = window.CatsLogic;

  // Everything happens in Set, with three sets and two functions between them.
  const SETS = { City: ['Oslo', 'Bergen', 'Graz'], Person: ['Ana', 'Ben'], Country: ['Norway', 'Austria'] };
  const NAMES = Object.keys(SETS);
  const FUNS = { f: { from: 'City', to: 'Country', map: [0, 0, 1], text: 'lies in' }, g: { from: 'Person', to: 'Country', map: [0, 1], text: 'comes from' } };
  // An arrow of the shape between objects that go to S and T can only go to one of these.
  const funFor = (S, T) => (S === T ? { name: 'id', map: SETS[S].map((_, i) => i) } : Object.entries(FUNS).map(([name, h]) => ({ name, ...h })).find(h => h.from === S && h.to === T) ?? null);

  // Shapes without their identities. at: position of each object in a drawing.
  const SHAPES = {
    'One point': { objects: ['1'], arrows: [], at: [[1, .5]] },
    'Two points': { objects: ['1', '2'], arrows: [], at: [[0, .5], [2, .5]] },
    'One arrow': { objects: ['1', '2'], arrows: [['u', 0, 1]], at: [[0, .5], [2, .5]] },
    'Two arrows into one': { objects: ['1', '2', '3'], arrows: [['u', 0, 2], ['v', 1, 2]], at: [[0, 0], [2, 0], [1, 1]] },
    'Two arrows out of one': { objects: ['1', '2', '3'], arrows: [['u', 2, 0], ['v', 2, 1]], at: [[0, 1], [2, 1], [1, 0]] },
    'Two parallel arrows': { objects: ['1', '2'], arrows: [['u', 0, 1], ['v', 0, 1]], at: [[0, .5], [2, .5]] },
  };

  // A diagram: a shape and the set for each of its objects. images[i] is null if no function is available.
  const images = (shape, sets) => SHAPES[shape].arrows.map(([, a, b]) => funFor(sets[a], sets[b]));
  const isFunctor = (shape, sets) => images(shape, sets).every(Boolean);
  // What you would see in the target: the sets that are hit, and the functions other than identities.
  const drawing = (shape, sets) => ({ sets: NAMES.filter(s => sets.includes(s)), funs: Object.keys(FUNS).filter(n => images(shape, sets).some(h => h?.name === n)) });
  // The compatible families: one element per object of the shape, respected by every function.
  function families(shape, sets) {
    const hs = images(shape, sets), out = [];
    const go = t => {
      if (t.length < sets.length) return SETS[sets[t.length]].forEach((_, i) => go([...t, i]));
      if (SHAPES[shape].arrows.every(([, a, b], k) => hs[k].map[t[a]] === t[b])) out.push(t);
    };
    go([]);
    return out;
  }
  const sameDrawing = (shape, sets) => {
    const key = (s, t) => JSON.stringify(drawing(s, t)), mine = key(shape, sets), out = [];
    for (const s of Object.keys(SHAPES)) for (const t of functions(SHAPES[s].objects.length, NAMES.length)) {
      const ts = t.map(i => NAMES[i]);
      if (isFunctor(s, ts) && key(s, ts) === mine && !(s === shape && ts.join() === sets.join())) out.push({ shape: s, sets: ts, limit: families(s, ts).length });
    }
    return out;
  };

  /* ---------- Building a cone ---------- */

  const SETUPS = {
    'Two points: the product': ['Two points', ['City', 'Person']],
    'One arrow': ['One arrow', ['City', 'Country']],
    'Two arrows into one': ['Two arrows into one', ['City', 'Person', 'Country']],
  };
  // legs[j][x]: the element of the j-th set that the j-th leg gives for x. One entry per arrow of the shape.
  const triangles = (shape, sets, legs) => SHAPES[shape].arrows.map(([name, a, b], k) => {
    const h = images(shape, sets)[k];
    return { name, a, b, fun: h.name, rows: legs[a].map((s, x) => ({ x, start: s, over: h.map[s], direct: legs[b][x], ok: h.map[s] === legs[b][x] })) };
  });
  const isCone = (shape, sets, legs) => triangles(shape, sets, legs).every(t => t.rows.every(r => r.ok));
  const conesFrom = (shape, sets, n) => {
    const per = sets.map(s => [...functions(n, SETS[s].length)]);
    const count = (j, legs) => (j === sets.length ? { all: 1, cones: +isCone(shape, sets, legs) }
      : per[j].map(l => count(j + 1, [...legs, l])).reduce((p, q) => ({ all: p.all + q.all, cones: p.cones + q.cones })));
    return count(0, []);
  };

  /* ---------- Which triangle comes from where ---------- */

  // Triangles in the picture of two cones over the same diagram: faces of c, faces of l, and sides that contain m.
  const allTriangles = shape => {
    const { arrows, objects } = SHAPES[shape];
    return [...arrows.map(([n, a, b]) => ({ kind: 'c', arrow: n, a, b })), ...arrows.map(([n, a, b]) => ({ kind: 'l', arrow: n, a, b })), ...objects.map((_, j) => ({ kind: 'm', a: j }))];
  };

  return { SETS, NAMES, FUNS, SHAPES, SETUPS, images, isFunctor, drawing, families, sameDrawing, triangles, isCone, conesFrom, allTriangles };
})();

(() => {
  if (!window.CatsUI) return;
  const L = window.CatsLogic1_2, { list, verdict, button, mount, register } = window.CatsUI;
  const marker = '<defs><marker id="mh" viewBox="0 0 10 10" refX="8" refY="5" markerWidth="8" markerHeight="8" markerUnits="userSpaceOnUse" orient="auto"><path d="M1,1 L9,5 L1,9" fill="none" stroke="context-stroke" stroke-width="1.5"/></marker></defs>';
  const many = (n, one, more = one + 's') => `${n} ${n === 1 ? one : more}`;
  const sub = s => s.replace(/_(\w)/, '<tspan dy="4" font-size="70%">$1</tspan><tspan dy="-4">\u200b</tspan>');
  const node = ([x, y], t, dim) => `<text x="${x}" y="${y + 6}" text-anchor="middle" style="font:italic 18px var(--serif);fill:var(--ink)${dim ? ';opacity:.25' : ''}">${sub(t)}</text>`;
  // An arrow between two points, shortened at both ends. side: where the label goes; bend: sideways offset of the middle.
  function arrow(p, q, label, { cls = '', side = 1, bend = 0, cut = [22, 24], at = .5, dim = false, width = '' } = {}) {
    const dx = q[0] - p[0], dy = q[1] - p[1], l = Math.hypot(dx, dy), u = [dx / l, dy / l], n = [u[1], -u[0]];
    const a = [p[0] + u[0] * cut[0] + n[0] * bend, p[1] + u[1] * cut[0] + n[1] * bend], b = [q[0] - u[0] * cut[1] + n[0] * bend, q[1] - u[1] * cut[1] + n[1] * bend];
    const off = side * (12 + Math.abs(n[0]) * Math.max(0, label.replace('_', '').length * 3.5 - 3)), t = [a[0] + (b[0] - a[0]) * at + n[0] * off, a[1] + (b[1] - a[1]) * at + n[1] * off + 5];
    return `<g class="map ${cls}"${dim ? ' style="opacity:.22"' : ''}><path d="M${a.map(v => v.toFixed(1))} L${b.map(v => v.toFixed(1))}" marker-end="url(#mh)"${width ? ` style="stroke-width:${width}"` : ''}/><text x="${t[0].toFixed(1)}" y="${t[1].toFixed(1)}">${sub(label)}</text></g>`;
  }
  const svg = (w, h, body, alt, max) => `<svg viewBox="0 0 ${w} ${h}" style="max-width:${max}rem;margin:auto" role="img" aria-label="${alt}">${marker}${body}</svg>`;

  /* ---------- 1. Drawing and diagram ---------- */

  register('x1_2-diagram', root => {
    let shape = 'Two points', sets = ['City', 'Person'];
    const start = { 'One point': ['City'], 'Two points': ['City', 'Person'], 'One arrow': ['City', 'Country'], 'Two arrows into one': ['City', 'Person', 'Country'], 'Two arrows out of one': ['Country', 'Country', 'City'], 'Two parallel arrows': ['City', 'Country'] };
    const where = { City: [60, 35], Person: [260, 35], Country: [160, 125] };
    const sends = (s, t) => L.SHAPES[s].objects.map((o, i) => `${o} ↦ ${t[i]}`).join(', ');
    mount(root, () => {
      const S = L.SHAPES[shape], hs = L.images(shape, sets), ok = L.isFunctor(shape, sets), pos = S.at.map(([x, y]) => [50 + x * 95, 35 + y * 90]);
      const left = svg(290, 160, S.arrows.map(([n, a, b], k) => arrow(pos[a], pos[b], n, { cut: [16, 18], bend: shape === 'Two parallel arrows' ? (k ? -9 : 9) : 0, side: shape === 'Two parallel arrows' && k ? -1 : 1 })).join('') + pos.map((p, i) => node(p, S.objects[i])).join(''), `the shape: ${shape}`, 17);
      let right = '', info;
      if (ok) {
        const d = L.drawing(shape, sets), fam = L.families(shape, sets), others = L.sameDrawing(shape, sets);
        const groups = [];
        for (const o of others) { const g = groups.find(([q]) => q.shape === o.shape && q.limit === o.limit); if (g) g[1]++; else groups.push([o, 1]); }
        right = svg(320, 160, d.funs.map(n => arrow(where[L.FUNS[n].from], where[L.FUNS[n].to], n, { cls: 'b', side: n === 'f' ? -1 : 1 })).join('') + d.sets.map(s => node(where[s], s)).join(''), `the drawing: ${list(d.sets)}${d.funs.length ? ` with ${list(d.funs)}` : ''}`, 19);
        const merged = new Set(sets).size < sets.length;
        info = `<li>${verdict(true, `<b>A functor</b>, so a diagram.${S.arrows.length ? ` ${S.arrows.map(([n], k) => `${n} ↦ ${hs[k].name}`).join(', ')}.` : ' There are no arrows to send, except identities.'}${merged ? ' It sends several objects to one set, and that is allowed.' : ''}</li>`)}
<li>A cone over it has <b>${many(S.objects.length, 'leg')}</b> and <b>${many(S.arrows.length, 'triangle')}</b> to check: one leg per object and one triangle per arrow of the <em>shape</em>, not of the drawing.</li>
<li>Its limit in <b>Set</b> has <b>${many(fam.length, 'element')}</b>: ${fam.map(t => `(${t.map((e, i) => L.SETS[sets[i]][e]).join(', ')})`).join(' ')}. ${S.objects.length === 1 ? 'With one point, this is the set itself.' : 'Each has one entry per object of the shape, and the functions must fit.'}</li>
<li>${others.length ? `<b>Other diagrams of this tool with the same drawing:</b> ${groups.map(([o, n]) => `${o.shape.toLowerCase()} (${sends(o.shape, o.sets)}${n > 1 ? `, and ${n - 1} more like it` : ''}): limit with ${many(o.limit, 'element')}`).join('; ')}.${others.some(o => o.limit !== fam.length) ? ' The drawing alone does not tell you the limit.' : ''}` : 'No other diagram of this tool has the same drawing.'}</li>`;
      } else {
        const bad = S.arrows.filter((_, k) => !hs[k]).map(([n, a, b]) => `${n} needs a function ${sets[a]} → ${sets[b]}`);
        info = `<li>${verdict(false, `<b>Not yet a functor.</b> ${bad.join('; ')}, and the tool has only f, g and the identities to offer. Set has other functions, which would give other diagrams. Choose other sets.`)}</li>`;
      }
      return `<h4>From a shape to a drawing</h4>
<p>Choose a shape and say to which set each of its objects goes. The functions available are f : City → Country (“lies in”), g : Person → Country (“comes from”) and the identities.</p>
<div class="bar">${Object.keys(L.SHAPES).map(n => button(n, n === shape, `data-act="shape:${n}"`)).join('')}</div>
${S.objects.map((o, i) => `<div class="bar">${o} ↦ ${L.NAMES.map(s => button(s, sets[i] === s, `data-act="set:${i}:${s}" aria-label="object ${o} goes to ${s}"`)).join('')}</div>`).join('')}
<div class="cols" style="grid-template-columns:repeat(auto-fit,minmax(13rem,1fr))"><div><b>The shape J</b>${left}</div><div><b>What you see in Set</b>${right || '<p>Nothing yet.</p>'}</div></div>
<ul class="checks" aria-live="polite">${info}</ul>`;
    }, d => {
      const [k, a, b] = (d.act ?? '').split(':');
      if (k === 'shape') { shape = a; sets = [...start[a]]; } else if (k === 'set') sets[+a] = b; else return false;
    });
  });

  /* ---------- 2. Build a cone ---------- */

  register('x1_2-cone', root => {
    let which, shape, sets, legs, pick, x, shrunk;
    const X = ['x', 'y'], first = { City: [0, 2], Person: [1, 1], Country: [0, 1] };
    const load = n => { which = n; [shape, sets] = L.SETUPS[n]; legs = sets.map(s => [...first[s]]); pick = 0; x = 0; shrunk = false; };
    load('Two arrows into one');
    // The naturality square of one arrow of the shape, or the triangle that is left when its upper side shrinks.
    function picture(t) {
      const A = sets[t.a], B = sets[t.b], r = t.rows[x];
      const el = ([px, py], s, cls = 'soft') => `<text x="${px}" y="${py}" text-anchor="middle" style="font:13px var(--sans);fill:var(--${cls})">${s}</text>`;
      const bl = [75, 150], br = [325, 150], a = `μ_${t.a + 1}`, b = `μ_${t.b + 1}`, end = r.ok ? 'good' : 'bad';
      const low = arrow(bl, br, t.fun, { cls: 'b', cut: [34, 44], side: 1 }) + node(bl, A) + node(br, B) + el([75, 176], L.SETS[A][r.start]) + el([325, 176], r.ok ? L.SETS[B][r.over] : `${L.SETS[B][r.over]} ≠ ${L.SETS[B][r.direct]}`, end);
      if (shrunk) return svg(400, 190, arrow([200, 40], bl, a, { cls: 'a', side: -1 }) + arrow([200, 40], br, b, { cls: 'a' }) + node([200, 40], 'X') + el([200, 20], X[x]) + low, `triangle from X to ${A} and ${B}`, 26);
      return svg(400, 190, arrow([75, 40], [325, 40], 'id', { cut: [22, 24] }) + arrow([75, 40], bl, a, { cls: 'a', side: 1 }) + arrow([325, 40], br, b, { cls: 'a', side: -1 }) + node([75, 40], 'X') + node([325, 40], 'X') + el([75, 20], X[x]) + el([325, 20], X[x]) + low, `square with corners X, X, ${A}, ${B}`, 26);
    }
    mount(root, () => {
      const S = L.SHAPES[shape], ts = L.triangles(shape, sets, legs), cone = L.isCone(shape, sets, legs), fam = L.families(shape, sets), n = L.conesFrom(shape, sets, 2), t = ts[pick];
      const name = e => `(${e.map((v, i) => L.SETS[sets[i]][v]).join(', ')})`;
      const grid = (s, j) => `<div><b>μ<sub>${S.objects[j]}</sub> : X → ${s}</b><div class="table"><table class="grid-table"><tr><th></th>${L.SETS[s].map(e => `<th scope="col">${e}</th>`).join('')}</tr>${X.map((e, i) => `<tr><th scope="row">${e}</th>${L.SETS[s].map((v, k) => `<td>${button(legs[j][i] === k ? '●' : '', legs[j][i] === k, `data-cell="${j},${i},${k}" aria-label="${e} goes to ${v}"`)}</td>`).join('')}</tr>`).join('')}</table></div></div>`;
      const checks = ts.map(q => { const bad = q.rows.filter(r => !r.ok), c = L.SETS[sets[q.b]]; return `<li>${verdict(!bad.length, `Triangle of ${q.name}: ${q.fun} ∘ μ<sub>${q.a + 1}</sub> ${bad.length ? '≠' : '='} μ<sub>${q.b + 1}</sub>.${bad.map(r => ` ${X[r.x]} goes to ${L.SETS[sets[q.a]][r.start]}, which gives ${c[r.over]}, but the direct leg says ${c[r.direct]}.`).join('')}`)}</li>`; }).join('');
      return `<h4>Build a cone, leg by leg</h4>
<p>The apex is a set X = {x, y}. Choose where each leg sends x and y.</p>
<div class="bar">${Object.keys(L.SETUPS).map(k => button(k, k === which, `data-act="load:${k}"`)).join('')}</div>
<div class="cols" style="grid-template-columns:repeat(auto-fit,minmax(12rem,1fr))">${sets.map(grid).join('')}</div>
${t ? `<div class="bar">Look at: ${ts.map((q, i) => button(`arrow ${q.name}`, i === pick, `data-act="arrow:${i}"`)).join('')}${X.map((e, i) => button(`element ${e}`, i === x, `data-act="x:${i}"`)).join('')}${button(shrunk ? 'Show the square again' : 'Shrink the identity', null, 'data-act="shrink"')}</div>${picture(t)}` : '<p>The shape has no arrows besides identities. So there is no square to draw, and any choice of legs is a cone.</p>'}
<ul class="checks" aria-live="polite">${checks}
<li>${cone ? `<b class="ok">This is a cone.</b> So there is exactly one m into the limit, and you can read it off: ${X.map((e, i) => `m(${e}) = ${name(legs.map(l => l[i]))}`).join(', ')}.${ts.length ? '' : ' These are the pairs you know from the product.'}` : `<b class="no">Not a cone.</b> ${X.filter((_, i) => ts.some(q => !q.rows[i].ok)).map(e => `${name(legs.map(l => l[X.indexOf(e)]))} for ${e}`).join(' and ')} is not in the limit, so there is no place for m to go.`}</li>
<li>The limit has ${many(fam.length, 'element')}: ${fam.map(name).join(' ')}.</li>
<li>With this X there are ${n.all} choices of legs, and ${n.cones === n.all ? 'all of them' : n.cones} are cones. That is ${fam.length} · ${fam.length}, the number of functions from X to the limit.</li></ul>`;
    }, d => {
      if (d.cell) { const [j, i, k] = d.cell.split(',').map(Number); legs[j][i] = k; x = i; return; }
      const [k, v] = (d.act ?? '').split(/:(.*)/);
      if (k === 'load') load(v); else if (k === 'arrow') pick = +v; else if (k === 'x') x = +v; else if (k === 'shrink') shrunk = !shrunk; else return false;
    });
  });

  /* ---------- 3. Three kinds of triangles ---------- */

  register('x1_2-triangles', root => {
    const CASES = { 'The product': 'Two points', 'Two arrows into one': 'Two arrows into one' };
    const KINDS = { c: 'μ is a cone', l: 'π is a cone', m: 'm fits the two cones' };
    let which = 'Two arrows into one', k = 0, said = {};
    const P = { 'Two points': { c: [70, 45], l: [290, 45], d: [[70, 235], [290, 235]], names: ['A', 'B'] }, 'Two arrows into one': { c: [60, 45], l: [300, 45], d: [[45, 190], [315, 190], [180, 285]], names: ['D(1)', 'D(2)', 'D(3)'] } };
    mount(root, () => {
      const shape = CASES[which], S = L.SHAPES[shape], ts = L.allTriangles(shape), t = ts[k], p = P[shape], answer = said[k], right = Object.entries(said).filter(([i, a]) => ts[i].kind === a).length;
      const on = { m: t.kind === 'm', leg: (who, j) => (t.kind === 'm' ? j === t.a : t.kind === who && (j === t.a || j === t.b)), base: i => t.kind !== 'm' && S.arrows[i][0] === t.arrow };
      const letter = { c: 'μ', l: 'π' }, apex = { c: 'c', l: 'lim D' };
      const draw = hot => {
        const o = is => ({ dim: !is, width: is ? '3' : '' });
        let s = on.m === hot ? arrow(p.c, p.l, 'm', { cls: 'c', cut: [16, 40], ...o(on.m) }) : '';
        for (const who of ['c', 'l']) p.d.forEach((q, j) => { const v = on.leg(who, j); if (v === hot) s += arrow(p[who], q, `${letter[who]}_${j + 1}`, { cls: who === 'c' ? 'a' : 'b', cut: [18, 24], side: (who === 'c') === (q[0] > p[who][0]) ? 1 : -1, at: .26, ...o(v) }); });
        S.arrows.forEach(([n, a, b], i) => { if (on.base(i) === hot) s += arrow(p.d[a], p.d[b], n === 'u' ? 'f' : 'g', { side: i ? 1 : -1, ...o(on.base(i)) }); });
        return s;
      };
      const corners = t.kind === 'm' ? ['c', 'lim D', p.names[t.a]] : [apex[t.kind], p.names[t.a], p.names[t.b]];
      const s = letter[t.kind] ?? '', fn = t.arrow === 'u' ? 'f' : 'g', si = i => `<sub>${i + 1}</sub>`;
      const eq = t.kind === 'm' ? `π${si(t.a)} ∘ m = μ${si(t.a)}` : `${fn} ∘ ${s}${si(t.a)} = ${s}${si(t.b)}`;
      const why = t.kind === 'm' ? `It contains m, so it is a condition on m. It has one leg of each cone, both ending at the same object ${p.names[t.a]}. No arrow of the diagram takes part.`
        : `It contains the arrow ${fn} of the diagram and two legs of the ${t.kind === 'c' ? 'left' : 'right'} cone. It commutes because ${s} is a natural transformation. It says nothing about m, and it is there before any m is chosen.`;
      return `<h4>Why does this triangle commute?</h4>
<p>Two cones over the same diagram: μ with apex c, and the limit cone π. Pick a triangle and say which fact makes it commute.</p>
<div class="bar">${Object.keys(CASES).map(n => button(n, n === which, `data-act="load:${n}"`)).join('')}</div>
<div class="bar">Triangle: ${ts.map((_, i) => button(i + 1, i === k, `data-act="t:${i}" aria-label="triangle ${i + 1}"`)).join('')}</div>
${svg(360, 310, draw(false) + draw(true) + node(p.c, 'c') + node([p.l[0] + 6, p.l[1]], 'lim D') + p.d.map((q, i) => node(q, p.names[i])).join(''), `two cones with the triangle ${corners.join(', ')} highlighted`, 25)}
<p>Corners: ${corners.join(', ')}. It commutes because …</p>
<div class="bar">${Object.entries(KINDS).map(([a, n]) => button(n, answer === a, `data-act="say:${a}"`)).join('')}</div>
<div aria-live="polite">${answer ? `<p>${verdict(answer === t.kind, answer === t.kind ? 'Right.' : `Not that one. The reason is: ${KINDS[t.kind]}.`)} The equation is <b>${eq}</b>. ${why}</p>` : ''}
<p>${right} of ${ts.length} named correctly. ${which === 'The product' ? 'The product has no other triangles, because its shape has no arrows. Every triangle in the old definition is about m.' : `There are ${many(S.arrows.length, 'triangle')} for μ, as many for π, and ${S.objects.length} for m: one for each object.`}</p></div>`;
    }, d => {
      const [a, v] = (d.act ?? '').split(/:(.*)/);
      if (a === 'load') { which = v; k = 0; said = {}; } else if (a === 't') k = +v; else if (a === 'say') said[k] = v; else return false;
    });
  });
})();
