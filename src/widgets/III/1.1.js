// Lecture III 1.1: Overview part 1. The logic is pure and tested in test/III/1.1.test.mjs.
window.CatsLogicIII1_1 = (() => {
  /* ---- Expressions: ['v', name], ['e'] or ['m', left, right] ---- */
  const v = x => ['v', x], e = ['e'], m = (l, r) => ['m', l, r];
  const show = (t, inner = false) => (t[0] === 'v' ? t[1] : t[0] === 'e' ? 'e' : `${inner ? '(' : ''}${show(t[1], true)} · ${show(t[2], true)}${inner ? ')' : ''}`);
  const letters = t => (t[0] === 'v' ? [t[1]] : t[0] === 'e' ? [] : [...letters(t[1]), ...letters(t[2])]);
  const subst = (t, s) => (t[0] === 'v' ? s(t[1]) : t[0] === 'e' ? t : m(subst(t[1], s), subst(t[2], s)));
  const evaluate = (A, env, t) => (t[0] === 'v' ? env(t[1]) : t[0] === 'e' ? A.unit : A.mul(evaluate(A, env, t[1]), evaluate(A, env, t[2])));
  const ALGEBRAS = {
    plus: { name: 'add', unit: 0, mul: (a, b) => a + b, monoid: true },
    times: { name: 'multiply', unit: 1, mul: (a, b) => a * b, monoid: true },
    text: { name: 'join text', unit: '', mul: (a, b) => a + b, monoid: true },
    minus: { name: 'subtract', unit: 0, mul: (a, b) => a - b, monoid: false },
  };

  /* ---- Substitution ---- */
  const TERMS = [m(v('x'), m(v('y'), e)), m(v('x'), m(v('y'), v('x'))), m(m(e, v('x')), v('x')), v('x')];
  const PARTS = [v('u'), v('v'), e, m(v('u'), v('v')), m(v('v'), m(v('u'), v('u')))];
  const VALUES = { plus: { u: 2, v: 5 }, times: { u: 2, v: 5 }, minus: { u: 2, v: 5 }, text: { u: 'u', v: 'v' } };
  const twoWays = (k, t, s) => {
    const A = ALGEBRAS[k], env = x => VALUES[k][x], big = subst(t, s), parts = {};
    for (const x of new Set(letters(t))) parts[x] = evaluate(A, env, s(x));
    return { big, late: evaluate(A, env, big), parts, early: evaluate(A, x => parts[x], t) };
  };

  /* ---- The laws as moves ---- */
  const STARTS = [m(m(v('x'), e), m(v('y'), v('z'))), m(m(m(v('x'), v('y')), e), v('z')), m(e, m(m(v('x'), v('y')), m(e, v('z'))))];
  const LAWVALUES = { plus: { x: 5, y: 3, z: 2 }, times: { x: 5, y: 3, z: 2 }, minus: { x: 5, y: 3, z: 2 }, text: { x: 'x', y: 'y', z: 'z' } };
  const at = (t, p) => [...p].reduce((s, i) => s[+i], t);
  const put = (t, p, s) => { if (!p) return s; const c = [...t]; c[+p[0]] = put(t[+p[0]], p.slice(1), s); return c; };
  const places = (t, p = '') => (t[0] === 'm' ? [p, ...places(t[1], p + 1), ...places(t[2], p + 2)] : []);
  const moves = t => places(t).flatMap(p => {
    const [, l, r] = at(t, p), out = [], add = (law, to) => out.push({ p, law, from: at(t, p), to, result: put(t, p, to) });
    if (l[0] === 'e') add('unit', r);
    if (r[0] === 'e') add('unit', l);
    if (l[0] === 'm') add('brackets to the right', m(l[1], m(l[2], r)));
    if (r[0] === 'm') add('brackets to the left', m(m(l, r[1]), r[2]));
    return out;
  });
  const swap = t => (t[0] === 'm' ? m(t[2], t[1]) : t);
  const forced = (s, t) => letters(s).join() === letters(t).join();

  /* ---- The diagonal ---- */
  const CHANGES = [
    { name: 'add 1 (2 becomes 0)', t: b => (b + 1) % 3 },
    { name: 'exchange 0 and 1', t: b => [1, 0, 2][b] },
    { name: 'everything becomes 2', t: () => 2 },
    { name: 'change nothing', t: b => b },
  ];
  const fixedOf = t => [0, 1, 2].filter(b => t(b) === b);
  const changed = (T, t) => T.map((row, a) => t(row[a]));
  const rowsEqual = (T, d) => T.flatMap((row, a) => (row.join() === d.join() ? [a] : []));

  /* ---- Paths in a diagram ---- */
  const up = s => s.toUpperCase(), rename = (f, t) => subst(t, x => v(f(x)));
  const NODES = { TX: 'Term X', TY: 'Term Y', LX: 'List X', LY: 'List Y', N: 'ℕ' };
  const ARROWS = {
    letX: { from: 'TX', to: 'LX', name: 'letters', code: 'letters', run: letters },
    mir: { from: 'TX', to: 'LX', name: 'mirror', code: 'mirror', run: t => letters(t).reverse() },
    ren: { from: 'TX', to: 'TY', name: 'rename f', code: 'mapTerm f', run: t => rename(up, t) },
    map: { from: 'LX', to: 'LY', name: 'map f', code: 'List.map f', run: xs => xs.map(up) },
    letY: { from: 'TY', to: 'LY', name: 'letters', code: 'letters', run: letters },
    lenX: { from: 'LX', to: 'N', name: 'length', code: 'List.length', run: xs => xs.length },
    lenY: { from: 'LY', to: 'N', name: 'length', code: 'List.length', run: xs => xs.length },
  };
  const SAMPLES = [...TERMS, ...STARTS, e];
  const endOf = path => (path.length ? ARROWS[path.at(-1)].to : 'TX');
  const runPath = (path, t) => path.reduce((x, a) => ARROWS[a].run(x), t);
  const formula = path => (path.length ? [...path].reverse().map(a => ARROWS[a].name).join(' ∘ ') : 'id');
  const code = path => path.reduce((c, a) => `${ARROWS[a].code} ${c.includes(' ') ? `(${c})` : c}`, 't');
  const agree = (p, q) => SAMPLES.filter(t => JSON.stringify(runPath(p, t)) !== JSON.stringify(runPath(q, t)));
  return { v, e, m, show, letters, subst, evaluate, ALGEBRAS, TERMS, PARTS, VALUES, twoWays, STARTS, LAWVALUES, moves, swap, forced,
    CHANGES, fixedOf, changed, rowsEqual, NODES, ARROWS, SAMPLES, endOf, runPath, formula, code, agree };
})();

(() => {
  if (!window.CatsUI) return;
  const L = window.CatsLogicIII1_1, { button, mount, verdict, register } = window.CatsUI;
  const value = x => (typeof x === 'string' ? `“${x}”` : String(x));
  const algebraBar = (now, keys = Object.keys(L.ALGEBRAS)) => `<div class="bar"><span>Algebra:</span>${keys.map(k => button(L.ALGEBRAS[k].name, k === now, `data-act="alg:${k}"`)).join('')}</div>`;

  // A tree as SVG. colour(path) gives the colour of the node at that path, or null.
  function tree(t, colour) {
    let leaf = 0, s = '', deep = 0;
    const place = (u, p) => {
      const kids = u[0] === 'm' ? [place(u[1], p + 1), place(u[2], p + 2)] : [];
      const x = kids.length ? (kids[0].x + kids[1].x) / 2 : leaf++ * 38, y = p.length * 44;
      deep = Math.max(deep, y);
      for (const k of kids) s = `<line x1="${x}" y1="${y}" x2="${k.x}" y2="${k.y}" stroke="var(--line)" stroke-width="2"/>` + s;
      const c = colour(p);
      s += `<circle cx="${x}" cy="${y}" r="14" fill="var(--panel)" stroke="${c ?? 'var(--soft)'}" stroke-width="${c ? 2.6 : 1.4}"/><text x="${x}" y="${y + 5}" text-anchor="middle" fill="${c ?? 'var(--ink)'}" style="font:600 14px var(--sans)">${u[0] === 'm' ? '·' : u[0] === 'e' ? 'e' : u[1]}</text>`;
      return { x, y };
    };
    place(t, '');
    const w = Math.max(1, leaf - 1) * 38 + 40;
    return `<svg viewBox="${leaf === 1 ? -39 : -20} -20 ${w} ${deep + 40}" style="max-width:${w * 1.15}px;margin:0 auto" role="img" aria-label="Tree of ${L.show(t)}">${s}</svg>`;
  }

  register('x1_1-subst', root => {
    let k = 1, s = { x: 3, y: 0 }, alg = 'plus';
    const paint = { x: 'var(--set)', y: 'var(--cat)' };
    const draw = mount(root, () => {
      const t = L.TERMS[k], sigma = x => L.PARTS[s[x]], r = L.twoWays(alg, t, sigma), names = [...new Set(L.letters(t))], origin = {};
      const mark = (u, p) => { if (u[0] === 'v') { const grow = (w, q) => { origin[q] = u[1]; if (w[0] === 'm') { grow(w[1], q + 1); grow(w[2], q + 2); } }; grow(sigma(u[1]), p); } else if (u[0] === 'm') { mark(u[1], p + 1); mark(u[2], p + 2); } };
      mark(t, '');
      const leaves = {}; (function go(u, p) { if (u[0] === 'v') leaves[p] = u[1]; else if (u[0] === 'm') { go(u[1], p + 1); go(u[2], p + 2); } })(t, '');
      const twice = names.filter(x => L.letters(t).filter(y => y === x).length > 1), kinds = names.map(x => sigma(x)[0]);
      let say;
      if (t[0] === 'v') say = 'The expression is a single variable, so the result is exactly what you chose for x. This is the first monad law: <code>subst (var x) σ = σ x</code>.';
      else if (kinds.every(q => q === 'v')) say = 'Every variable was replaced by a variable. The tree keeps its shape, and only the names change. This special case is <code>map</code>, that is, renaming.';
      else {
        say = 'The upper part of the tree is untouched. Only the leaves with variables were replaced by trees.';
        if (twice.length) say += ` The variable ${twice.join(' and ')} occurs twice, so its tree was copied to both places.`;
        if (kinds.includes('e')) say += ' Where you chose e, the variable has disappeared, but the unit is still in the tree. No law has been used to remove it.';
      }
      const parts = names.map(x => `${x} = ${value(r.parts[x])}`).join(', ');
      return `<h4>Replace leaves by trees</h4>
<div class="bar"><label>Expression: <select data-s="t">${L.TERMS.map((u, i) => `<option value="${i}"${i === k ? ' selected' : ''}>${L.show(u)}</option>`).join('')}</select></label>
${names.map(x => `<label><b style="color:${paint[x]}">${x}</b> becomes <select data-s="${x}">${L.PARTS.map((u, i) => `<option value="${i}"${i === s[x] ? ' selected' : ''}>${L.show(u)}</option>`).join('')}</select></label>`).join('')}</div>
<div class="cols" style="grid-template-columns:repeat(auto-fit,minmax(9rem,1fr))"><div><p>before: <b>${L.show(t)}</b></p>${tree(t, p => (leaves[p] ? paint[leaves[p]] : null))}</div>
<div><p>after: <b>${L.show(r.big)}</b></p>${tree(r.big, p => (origin[p] ? paint[origin[p]] : null))}</div></div>
${algebraBar(alg)}
<div aria-live="polite"><p>${say}</p>
<ul class="checks"><li>Build first: with u = ${value(L.VALUES[alg].u)} and v = ${value(L.VALUES[alg].v)}, the tree on the right has the value <b>${value(r.late)}</b>.</li>
<li>Evaluate the parts first: ${parts}. With these values, the tree on the left has the value <b>${value(r.early)}</b>.</li>
<li>${verdict(r.late === r.early, 'Both ways agree.')}${L.ALGEBRAS[alg].monoid ? '' : ' Subtraction is not associative, and still they agree. This equation does not depend on the laws of the operation.'}</li></ul></div>`;
    }, d => { if (d.act?.startsWith('alg:')) alg = d.act.slice(4); else return false; });
    root.addEventListener('change', ev => { const n = ev.target.dataset.s; if (n === 't') k = +ev.target.value; else s[n] = +ev.target.value; draw(); root.querySelector(`[data-s=${n}]`)?.focus(); });
  });

  register('x1_1-laws', root => {
    let k = 0, trail = [L.STARTS[0]], cheats = 0;
    const draw = mount(root, () => {
      const start = L.STARTS[k], now = trail.at(-1), ms = L.moves(now), same = L.forced(start, now);
      const rows = Object.entries(L.ALGEBRAS).map(([id, A]) => {
        const env = x => L.LAWVALUES[id][x], a = L.evaluate(A, env, start), b = L.evaluate(A, env, now);
        return `<tr><td>${A.name}</td><td>${value(a)}</td><td>${value(b)}</td><td>${verdict(a === b, a === b ? 'same' : 'changed')}</td></tr>`;
      }).join('');
      let say;
      if (trail.length === 1) say = 'Choose a move. Each one applies a law of monoids at one place.';
      else if (!same) say = 'The order of the variables has changed. No sequence of monoid laws does that. Adding and multiplying cannot see it, because they are commutative. Joining text can.';
      else if (cheats) say = 'You used the forbidden move, but the variables are back in their old order. So there is also a way that uses only the laws.';
      else say = 'Only laws were used, so the values in the first three rows cannot change. In the last row they may: subtraction is not associative, and e is a unit for it only on the right.';
      const done = L.letters(now).length && !ms.some(q => q.law !== 'brackets to the left');
      if (done && same) say += ' No unit is left, and all brackets stand on the right. Whatever you do before, every way of tidying up ends here.';
      return `<h4>What can the laws do?</h4>
<div class="bar"><label>Start: <select data-s="k">${L.STARTS.map((u, i) => `<option value="${i}"${i === k ? ' selected' : ''}>${L.show(u)}</option>`).join('')}</select></label></div>
<p style="font-size:1.15rem">now: <b>${L.show(now)}</b></p>
<p>List of variables: <b>[${L.letters(now).join(', ')}]</b></p>
<div class="bar">${ms.map((q, i) => button(`${L.show(q.from)} &nbsp;→&nbsp; ${L.show(q.to)}`, null, `data-act="m:${i}" title="${q.law}"`)).join('')}</div>
<div class="bar">${button('Forbidden: swap the two halves', null, 'data-act="swap"')}${button('Undo', null, `data-act="undo"${trail.length > 1 ? '' : ' disabled'}`)}</div>
<div aria-live="polite"><p>${say}</p></div>
<div class="table"><table><thead><tr><th>x, y, z = 5, 3, 2</th><th>at the start</th><th>now</th><th></th></tr></thead><tbody>${rows}</tbody></table></div>`;
    }, d => {
      const now = trail.at(-1);
      if (d.act?.startsWith('m:')) trail.push(L.moves(now)[+d.act.slice(2)].result);
      else if (d.act === 'swap') { trail.push(L.swap(now)); cheats = cheats || trail.length; }
      else if (d.act === 'undo') { trail.pop(); if (trail.length < cheats) cheats = 0; }
      else return false;
    });
    root.addEventListener('change', ev => { k = +ev.target.value; trail = [L.STARTS[k]]; cheats = 0; draw(); root.querySelector('select').focus(); });
  });

  register('x1_1-diagonal', root => {
    let T = [[0, 1, 2, 0], [1, 1, 0, 2], [2, 0, 0, 1], [0, 0, 1, 2]], c = 0, copied = false;
    const draw = mount(root, () => {
      const { t, name } = L.CHANGES[c], d = L.changed(T, t), hits = L.rowsEqual(T, d), fix = L.fixedOf(t);
      let say;
      if (hits.length) {
        const a = hits[0], b = T[a][a];
        say = `${verdict(true, `The new row is row ${a} of the table.`)} Where row ${a} meets the diagonal, the table has ${b}, and the new row has the changed value ${t(b)}. Since the rows are equal, ${b} = ${t(b)}: the change leaves ${b} where it is. This is the fixed point that the theorem promises.`;
      } else {
        say = `${verdict(false, 'The new row is not in the table.')} `;
        if (!fix.length) say += `It cannot be. It differs from row 0 in column 0, from row 1 in column 1, and so on, because this change moves every value.${copied ? ' Copying it into row 0 did not help: the diagonal goes through row 0, so the new row has changed as well.' : ''}`;
        else say += `But this change leaves ${fix.join(' and ')} where ${fix.length > 1 ? 'they are' : 'it is'}, so nothing forbids it. Put ${fix[0]} into row 0, column 0, and then press the button.`;
      }
      return `<h4>Walk along the diagonal</h4>
<p>Each row is a function from {0, 1, 2, 3} to {0, 1, 2}. Click an entry to change it.</p>
<div class="bar"><label>Change on the diagonal: <select data-s="c">${L.CHANGES.map((x, i) => `<option value="${i}"${i === c ? ' selected' : ''}>${x.name}</option>`).join('')}</select></label></div>
<div class="table"><table class="grid-table"><thead><tr><th></th>${[0, 1, 2, 3].map(j => `<th>${j}</th>`).join('')}</tr></thead><tbody>
${T.map((row, a) => `<tr><th${hits.includes(a) ? ' class="hot"' : ''}>row ${a}</th>${row.map((b, j) => `<td${a === j ? ' class="hot"' : ''}><button data-cell="${a}${j}" aria-label="row ${a}, column ${j}: ${b}">${b}</button></td>`).join('')}</tr>`).join('')}
<tr><th>new row</th>${d.map(b => `<td><b>${b}</b></td>`).join('')}</tr></tbody></table></div>
<div class="bar">${button('Copy the new row into row 0', null, 'data-act="copy"')}</div>
<div aria-live="polite"><p>${say}</p></div>`;
    }, d => {
      if (d.cell) { const [a, j] = [...d.cell].map(Number); T[a][j] = (T[a][j] + 1) % 3; copied = false; }
      else if (d.act === 'copy') { T[0] = L.changed(T, L.CHANGES[c].t); copied = true; }
      else return false;
    });
    root.addEventListener('change', ev => { c = +ev.target.value; copied = false; draw(); root.querySelector('select').focus(); });
  });

  register('x1_1-paths', root => {
    let paths = [['letX', 'map'], ['ren', 'letY']], on = 0, k = 1, note = '';
    const P = { TX: [42, 40], LX: [205, 40], TY: [42, 170], LY: [205, 170], N: [335, 105] };
    const G = { letX: ['M74,32 Q122,8 172,32', 122, 13], mir: ['M74,48 Q122,72 172,48', 122, 77], ren: ['M42,58 L42,150', 48, 109, 'start'], map: ['M205,58 L205,150', 211, 109, 'start'], letY: ['M74,170 L172,170', 122, 188], lenX: ['M236,50 L320,96', 288, 66, 'start'], lenY: ['M236,160 L320,114', 288, 152, 'start'] };
    const show = x => (Array.isArray(x) ? (x[0] === 'm' || x[0] === 'e' || x[0] === 'v' ? L.show(x) : `[${x.join(', ')}]`) : String(x));
    const typed = (path, t) => { const x = L.runPath(path, t), n = L.endOf(path); return n[0] === 'T' ? L.show(x) : n[0] === 'L' ? `[${x.join(', ')}]` : show(x); };
    const draw = mount(root, () => {
      const [p, q] = paths, t = L.SAMPLES[k], meet = L.endOf(p) === L.endOf(q), bad = meet ? L.agree(p, q) : [], equal = p.join() === q.join();
      let s = '<defs><marker id="pd" viewBox="0 0 10 10" refX="8" refY="5" markerWidth="9" markerHeight="9" markerUnits="userSpaceOnUse" orient="auto"><path d="M1,1 L9,5 L1,9" fill="none" stroke="context-stroke" stroke-width="1.5"/></marker></defs>';
      for (const [id, [d, x, y, anchor = 'middle']] of Object.entries(G)) {
        const a = L.ARROWS[id], cls = p.includes(id) && q.includes(id) ? 'hot' : p.includes(id) ? 'a' : q.includes(id) ? 'b' : '', w = p.includes(id) || q.includes(id) ? ' style="stroke-width:3"' : '';
        s += `<g class="map ${cls}" role="button" tabindex="0" data-arrow="${id}" aria-label="${a.name} from ${L.NODES[a.from]} to ${L.NODES[a.to]}"><path class="hit" d="${d}" style="stroke:transparent;stroke-width:18"/><path d="${d}"${w} marker-end="url(#pd)"/><text x="${x}" y="${y}" style="font:13px var(--sans);text-anchor:${anchor}">${a.name}</text></g>`;
      }
      for (const [n, [x, y]] of Object.entries(P)) s += `<text x="${x}" y="${y + 5}" text-anchor="middle" fill="var(--ink)" style="font:600 14px var(--sans)">${L.NODES[n]}</text>`;
      let say;
      if (!meet) say = `The paths end at different places, ${L.NODES[L.endOf(p)]} and ${L.NODES[L.endOf(q)]}. So there is nothing to compare: an equation needs two arrows with the same source and the same target. Go on with one of them.`;
      else if (equal) say = 'Both paths are the same path. The equation is true, and says nothing.';
      else if (!bad.length) say = `${verdict(true, 'Equal for all sample expressions.')} ${L.endOf(p) === 'N' ? 'Each path counts the variables. Neither new names nor the reading direction change their number.' : 'It does not matter whether you rename before or after reading.'}`;
      else say = `${verdict(false, `Different, for instance for ${L.show(bad[0])}.`)} One path reads from left to right, the other from right to left. The picture has both arrows, but this part of it does not commute.`;
      return `<h4>From a picture to an equation, and to a program</h4>
<p>Click arrows to extend the chosen path. Every path starts at Term X. Here f turns small letters into capital ones, and mirror reads the variables from right to left.</p>
<div class="bar"><label>Expression t: <select data-s="k" aria-label="sample">${L.SAMPLES.map((u, i) => `<option value="${i}"${i === k ? ' selected' : ''}>${L.show(u)}</option>`).join('')}</select></label></div>
<div class="bar">${button('Path 1', on === 0, 'data-act="on:0"')}${button('Path 2', on === 1, 'data-act="on:1"')}${button('Clear this path', null, `data-act="clear"${paths[on].length ? '' : ' disabled'}`)}</div>
<svg viewBox="0 0 390 200" style="max-width:520px;margin:auto">${s}</svg>
<div aria-live="polite">${note ? `<p class="no">${note}</p>` : ''}
<div class="table"><table><thead><tr><th></th><th>as an equation</th><th>as a program</th><th>result</th></tr></thead><tbody>
${paths.map((x, i) => `<tr><td style="color:var(--${i ? 'cat' : 'set'});font-weight:600">${i + 1}</td><td>${L.formula(x)}</td><td><code>${L.code(x)}</code></td><td>${typed(x, t)}</td></tr>`).join('')}</tbody></table></div>
<p>${say}</p></div>`;
    }, d => {
      note = '';
      if (d.arrow) {
        const a = L.ARROWS[d.arrow], end = L.endOf(paths[on]);
        if (a.from !== end) note = `Path ${on + 1} has arrived at ${L.NODES[end]}, and this arrow starts at ${L.NODES[a.from]}. They cannot be composed.${end === 'N' ? ' No arrow of this picture leaves ℕ. Clear the path to begin again.' : ''}`;
        else paths[on] = [...paths[on], d.arrow];
      } else if (d.act?.startsWith('on:')) on = +d.act.slice(3);
      else if (d.act === 'clear') paths[on] = [];
      else return false;
    });
    root.addEventListener('change', ev => { k = +ev.target.value; draw(); root.querySelector('select').focus(); });
  });
})();
