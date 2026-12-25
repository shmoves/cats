// Lecture 5.2. CatsLogic5_2 is pure and tested in test/5.2.test.mjs; the rest draws it.
window.CatsLogic5_2 = (() => {
  // A type expression is {k:'num',n,name?} | {k:'var',v} | {k:'sum'|'prod',l,r} | {k:'opt',x}.
  const NAMES = { void: ['num', 0, 'Void'], empty: ['num', 0, 'Void'], unit: ['num', 1, 'Unit'], bool: ['num', 2, 'Bool'] };
  const INFINITE = ['nat', 'int', 'string', 'list', 'float', 'char'];
  const MAX_DEGREE = 6, MAX_LENGTH = 80;
  function parse(src) {
    if (src.length > MAX_LENGTH) throw new Error(`Please keep the expression under ${MAX_LENGTH} characters.`);
    const toks = src.match(/[A-Za-z]+|\d+|\S/g) ?? [];
    let i = 0;
    const is = s => s.includes(toks[i]);
    const sum = () => { const l = prod(); if (is(['+', '⊕'])) { i++; return { k: 'sum', l, r: sum() }; } return l; };
    const prod = () => { const l = pow(); if (is(['*', '×', '·'])) { i++; return { k: 'prod', l, r: prod() }; } return l; };
    const pow = () => {
      const base = atom();
      if (toks[i] !== '^') return base;
      const t = toks[++i]; i++;
      if (!/^\d+$/.test(t ?? '') || +t > MAX_DEGREE) throw new Error(`After ^ I need a number from 0 to ${MAX_DEGREE}.`);
      if (+t === 0) return { k: 'num', n: 1, name: 'Unit' };
      let e = base;
      for (let j = 1; j < +t; j++) e = { k: 'prod', l: base, r: e };
      return e;
    };
    const atom = () => {
      const t = toks[i++];
      if (t === undefined) throw new Error('Something is missing at the end.');
      if (t === '(') { const e = sum(); if (toks[i++] !== ')') throw new Error('A closing bracket is missing.'); return e; }
      if (/^\d+$/.test(t)) { if (+t > 9) throw new Error('Numbers go up to 9 here.'); return { k: 'num', n: +t }; }
      if (/^[abc]$/i.test(t)) return { k: 'var', v: t.toUpperCase() };
      const low = t.toLowerCase();
      if (NAMES[low]) { const [k, n, name] = NAMES[low]; return { k, n, name }; }
      if (low === 'option' || low === 'maybe') return { k: 'opt', x: atom() };
      if (INFINITE.includes(low)) throw new Error(`${t} has infinitely many elements (or, on a real machine, too many to list). Use a small type instead.`);
      throw new Error(`I do not understand “${t}”. Use A, B, C, the numbers 0 to 9, Void, Unit, Bool, Option, +, ×, ^ and brackets.`);
    };
    if (!toks.length) throw new Error('Type an expression, for example A × (B + 1).');
    const e = sum();
    if (i < toks.length) throw new Error(`I expected + or × before “${toks[i]}”.`);
    const p = poly(e);
    for (const m of p.keys()) if (m.split(',').some(d => +d > MAX_DEGREE)) throw new Error(`That is a product with more than ${MAX_DEGREE} copies of one type. Please use fewer.`);
    return e;
  }
  const size = (e, env) => {
    switch (e.k) {
      case 'num': return BigInt(e.n);
      case 'var': return BigInt(env[e.v]);
      case 'opt': return 1n + size(e.x, env);
      case 'sum': return size(e.l, env) + size(e.r, env);
      default: return size(e.l, env) * size(e.r, env);
    }
  };
  const sub = n => String(n).replace(/\d/g, d => '₀₁₂₃₄₅₆₇₈₉'[d]);
  const wrap = s => (/^(inl|inr|some) /.test(s) ? `(${s})` : s);
  function* elements(e, env) {
    switch (e.k) {
      case 'num':
        if (e.name === 'Bool') { yield 'true'; yield 'false'; } else if (e.n === 1) yield '()'; else for (let i = 0; i < e.n; i++) yield String(i);
        return;
      case 'var': for (let i = 1; i <= env[e.v]; i++) yield e.v.toLowerCase() + sub(i); return;
      case 'opt': yield 'none'; for (const x of elements(e.x, env)) yield 'some ' + wrap(x); return;
      case 'sum': for (const x of elements(e.l, env)) yield 'inl ' + wrap(x); for (const y of elements(e.r, env)) yield 'inr ' + wrap(y); return;
      default:
        // Without this test, Void on the right would make us walk through everything on the left.
        if (size(e.r, env) === 0n) return;
        for (const x of elements(e.l, env)) for (const y of elements(e.r, env)) yield `(${x}, ${y})`;
    }
  }
  const take = (it, n) => { const out = []; for (const x of it) { if (out.length === n) break; out.push(x); } return out; };
  // The expanded form: a map from exponents "a,b,c" to a natural number.
  function poly(e) {
    const one = (m, n) => new Map(n ? [[m, BigInt(n)]] : []);
    const add = (p, q) => { const r = new Map(p); for (const [m, c] of q) r.set(m, (r.get(m) ?? 0n) + c); return r; };
    switch (e.k) {
      case 'num': return one('0,0,0', e.n);
      case 'var': return one({ A: '1,0,0', B: '0,1,0', C: '0,0,1' }[e.v], 1);
      case 'opt': return add(one('0,0,0', 1), poly(e.x));
      case 'sum': return add(poly(e.l), poly(e.r));
      default: {
        const p = poly(e.l), q = poly(e.r);
        let r = new Map();
        for (const [m, c] of p) for (const [n, d] of q) { const ns = n.split(','); r = add(r, new Map([[m.split(',').map((x, i) => +x + +ns[i]).join(), c * d]])); }
        return r;
      }
    }
  }
  const samePoly = (p, q) => p.size === q.size && [...p].every(([m, c]) => q.get(m) === c);
  const showPoly = p => {
    if (!p.size) return '0';
    const deg = m => m.split(',').reduce((s, x) => s + +x, 0);
    return [...p].sort(([m], [n]) => deg(n) - deg(m) || (m < n ? 1 : -1)).map(([m, c]) => {
      const vars = m.split(',').map((d, i) => (+d ? 'ABC'[i] + (+d > 1 ? '⁰¹²³⁴⁵⁶⁷⁸⁹'[d] : '') : '')).join('');
      return vars ? (c > 1n ? c : '') + vars : String(c);
    }).join(' + ');
  };
  const prec = { sum: 1, prod: 2, opt: 3, num: 4, var: 4 };
  // show(e) prints types; show(e, env) puts the sizes in.
  const show = (e, env, ctx = 0) => {
    let s;
    if (e.k === 'num') s = env || !e.name ? String(e.n) : e.name;
    else if (e.k === 'var') s = env ? String(env[e.v]) : e.v;
    else if (e.k === 'opt') { if (env) return show({ k: 'sum', l: { k: 'num', n: 1 }, r: e.x }, env, ctx); s = 'Option ' + show(e.x, env, 4); }
    else { const p = prec[e.k]; s = `${show(e.l, env, p + 1)} ${e.k === 'sum' ? '+' : '×'} ${show(e.r, env, p)}`; }
    return prec[e.k] < ctx ? `(${s})` : s;
  };
  // Sizes for A, B, C at which the two expressions differ, smallest first. Polynomials of degree
  // at most 6 in each variable that agree on 0..6 in every variable are the same polynomial.
  const separate = (e, f) => {
    let best = null;
    for (let A = 0; A <= MAX_DEGREE; A++) for (let B = 0; B <= MAX_DEGREE; B++) for (let C = 0; C <= MAX_DEGREE; C++) {
      const env = { A, B, C };
      if ((!best || A + B + C < best.A + best.B + best.C) && size(e, env) !== size(f, env)) best = env;
    }
    return best;
  };
  const compare = (e, f, env) => {
    const l = size(e, env), r = size(f, env);
    if (JSON.stringify(e) === JSON.stringify(f)) return { verdict: 'equal', l, r };
    if (samePoly(poly(e), poly(f))) return { verdict: 'iso', l, r };
    return { verdict: l === r ? 'coincidence' : 'different', l, r, at: separate(e, f) };
  };

  // Laws seen as one grid, whose cells have an address on each side.
  const names = (x, n) => Array.from({ length: n }, (_, i) => x + sub(i + 1));
  const LAWS = {
    'A × B ≅ B × A': { uses: 'AB', cols: s => names('b', s.B).map(b => ({ head: b, left: a => `(${a}, ${b})`, right: a => `(${b}, ${a})` })) },
    'A × 1 ≅ A': { uses: 'A', cols: () => [{ head: '()', left: a => `(${a}, ())`, right: a => a }] },
    'A × 0 ≅ 0': { uses: 'A', cols: () => [] },
    'A × (B + C) ≅ A × B + A × C': { uses: 'ABC', cols: s => [
      ...names('b', s.B).map(b => ({ head: `inl ${b}`, group: 0, left: a => `(${a}, inl ${b})`, right: a => `inl (${a}, ${b})` })),
      ...names('c', s.C).map(c => ({ head: `inr ${c}`, group: 1, left: a => `(${a}, inr ${c})`, right: a => `inr (${a}, ${c})` }))] },
  };
  const grid = (law, s) => ({ rows: names('a', s.A), cols: LAWS[law].cols(s) });

  // Lists over k letters.
  const lists = (k, n) => (n === 0 ? 1n : BigInt(k) ** BigInt(n));
  const shorter = (k, n) => { let t = 0n; for (let i = 0; i < n; i++) t += lists(k, i); return t; };
  const listsOf = function* (k, n) { if (n === 0) { yield []; return; } for (let a = 1; a <= k; a++) for (const as of listsOf(k, n - 1)) yield [a, ...as]; };
  const formula = k => (k === 1 ? null : k === 0 ? '1' : k === 2 ? '−1' : `−1/${k - 1}`);
  return { parse, size, elements, take, poly, samePoly, showPoly, show, separate, compare, LAWS, grid, lists, shorter, listsOf, formula, sub };
})();

(() => {
  const L = window.CatsLogic5_2, { button, mount, register, verdict } = window.CatsUI;
  const esc = s => String(s).replace(/[&<>"]/g, c => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;' }[c]));
  const chips = xs => `<span style="display:flex;flex-wrap:wrap;gap:.3rem">${xs.map(x => `<code>${esc(x)}</code>`).join('')}</span>`;
  const plural = (n, w) => `${n} ${w}${n === 1 || n === 1n ? '' : 's'}`;
  const stepper = (name, value, lo, hi) => `<span style="white-space:nowrap">|${name}| = <b>${value}</b> <button data-act="dec:${name}" aria-label="make ${name} smaller"${value <= lo ? ' disabled' : ''}>−</button> <button data-act="inc:${name}" aria-label="make ${name} bigger"${value >= hi ? ' disabled' : ''}>+</button></span>`;
  const step = (sizes, act) => { const [, dir, v] = act.match(/^(inc|dec):(.)$/) ?? []; if (v) sizes[v] += dir === 'inc' ? 1 : -1; return !!v; };

  register('x5_2-types', root => {
    const presets = {
      'Distributive law': ['A × (B + C)', 'A × B + A × C'], 'Order of a pair': ['A × B', 'B × A'], 'Void is neutral': ['A + Void', 'A'],
      'Two copies': ['A + A', 'Bool × A'], 'Sum or product?': ['A + A', 'A × A'], 'The wrong way round': ['A + B × C', '(A + B) × (A + C)'], 'Option': ['Option (Option A)', '2 + A'],
    };
    const env = { A: 2, B: 1, C: 2 };
    root.innerHTML = `<h4>Type calculator</h4>
<p>Two type expressions. Edit them, or change how many elements A, B and C have. You may use <code>Void</code>, <code>Unit</code>, <code>Bool</code>, <code>Option X</code>, digits, <code>+</code>, <code>×</code> (or <code>*</code>), <code>^</code> and brackets.</p>
<div class="bar">${Object.keys(presets).map(n => `<button data-preset="${n}">${n}</button>`).join('')}</div>
<div class="bar">${['Left', 'Right'].map(n => `<label style="flex:1 1 14rem">${n}: <input type="text" data-side="${n}" autocomplete="off" autocapitalize="off" spellcheck="false" style="width:100%;font:.95rem var(--mono);padding:.4rem;color:var(--ink);background:var(--bg);border:1px solid var(--line);border-radius:6px"></label>`).join('')}</div>
<div class="bar" data-sizes></div><div data-out aria-live="polite"></div>`;
    const inputs = [...root.querySelectorAll('input')], sizes = root.querySelector('[data-sizes]'), out = root.querySelector('[data-out]');
    const side = (name, e) => {
      const n = L.size(e, env), shown = L.take(L.elements(e, env), 24), sum = L.show(e, env);
      return `<div><b>${name}: ${esc(L.show(e))}</b><br>Size: ${sum === String(n) ? '' : `${esc(sum)} = `}<b>${n}</b><br>Expanded: ${L.showPoly(L.poly(e))}
<div style="margin-top:.4rem">${n === 0n ? '<em>No elements at all.</em>' : chips(shown)}${n > 24n ? ` and ${n - 24n} more` : ''}</div></div>`;
    };
    const update = () => {
      const active = root.contains(document.activeElement) ? document.activeElement.dataset.act : null;
      sizes.innerHTML = 'ABC'.split('').map(v => stepper(v, env[v], 0, 4)).join(' &nbsp; ');
      if (active) (sizes.querySelector(`[data-act="${active}"]:not(:disabled)`) ?? sizes.querySelector(`[data-act$="${active.slice(-2)}"]:not(:disabled)`))?.focus({ preventScroll: true });
      const now = inputs.map(i => i.value);
      for (const b of root.querySelectorAll('[data-preset]')) b.setAttribute('aria-pressed', String(presets[b.dataset.preset].every((v, i) => v === now[i])));
      const es = [], errors = [];
      inputs.forEach((i, k) => { try { es[k] = L.parse(i.value); } catch (x) { errors.push(`<p><span class="no">${i.dataset.side}:</span> ${esc(x.message)}</p>`); } i.setAttribute('aria-invalid', String(!es[k])); });
      if (errors.length) return void (out.innerHTML = errors.join(''));
      const [e, f] = es, c = L.compare(e, f, env);
      const at = c.at && `|A| = ${c.at.A}, |B| = ${c.at.B}, |C| = ${c.at.C}`;
      const text = {
        equal: 'The same expression twice. These types are <b>equal</b>, and the identity function is an isomorphism.',
        iso: `<span class="ok">Isomorphic, for all A, B and C.</span> The expressions differ, but both expand to the same polynomial, so the laws of this chapter rewrite one into the other. ${c.l === 0n ? 'At these sizes both are empty.' : 'Compare the two lists of elements: same information, different packaging.'}`,
        coincidence: `<span class="no">A coincidence.</span> At these sizes both have ${plural(c.l, 'element')}, so some one-to-one matching exists. But it is not a law: at ${at} the sizes are ${c.at && L.size(e, c.at)} and ${c.at && L.size(f, c.at)}.`,
        different: `<span class="no">Not isomorphic.</span> ${c.l} is not ${c.r}, so every function between them collapses or misses something.${(c.l === 0n) === (c.r === 0n) ? ' Still, both have at least one element. The question “is there an element at all?” cannot tell them apart here.' : ''}`,
      }[c.verdict];
      out.innerHTML = `<div class="cols" style="grid-template-columns:repeat(auto-fit,minmax(min(100%,15rem),1fr))">${side('Left', e)}${side('Right', f)}</div><p>${text}</p>`;
    };
    const load = n => presets[n].forEach((v, i) => { inputs[i].value = v; });
    root.addEventListener('input', update);
    root.addEventListener('click', e => {
      const b = e.target.closest('button');
      if (!b) return;
      if (b.dataset.preset) load(b.dataset.preset); else step(env, b.dataset.act);
      update();
    });
    load('Distributive law'); update();
  });

  register('x5_2-grid', root => {
    let law = 'A × (B + C) ≅ A × B + A × C', pick = [0, 0];
    const s = { A: 2, B: 2, C: 1 };
    mount(root, () => {
      const { rows, cols } = L.grid(law, s), [lhs, rhs] = law.split(' ≅ '), n = rows.length * cols.length;
      if (!rows[pick[0]] || !cols[pick[1]]) pick = [0, 0];
      const chosen = n > 0, a = rows[pick[0]], col = cols[pick[1]];
      const bg = c => (c.group === 1 ? 'var(--cat-bg)' : c.group === 0 ? 'var(--set-bg)' : 'transparent');
      const table = `<div class="table"><table class="grid-table" style="width:auto"><tr><th></th>${cols.map(c => `<th scope="col" style="background:${bg(c)}">${c.head}</th>`).join('')}${cols.length ? '' : '<td><em>no columns</em></td>'}</tr>${rows.map((r, i) => `<tr><th scope="row">${r}</th>${cols.map((c, j) => `<td style="background:${bg(c)}">${button(i === pick[0] && j === pick[1] ? '●' : '', i === pick[0] && j === pick[1], `data-cell="${i},${j}" aria-label="${c.left(r)}"`)}</td>`).join('')}${cols.length ? '' : '<td></td>'}</tr>`).join('')}</table></div>`;
      const why = law === 'A × 0 ≅ 0' ? `A pair needs a second part, and 0 has none to offer. So there are no columns, and no cells${s.A ? `, although A has ${plural(s.A, 'element')}` : ''}. Both sides are empty.`
        : !rows.length ? 'A is empty, so there are no rows and no cells. Both sides are empty, and the law still holds.'
        : 'There are no columns, so there are no cells. Both sides are empty, and the law still holds.';
      const count = law.includes('+') ? `Left: ${s.A} × (${s.B} + ${s.C}) = ${n}. Right: ${s.A} × ${s.B} + ${s.A} × ${s.C} = ${s.A * s.B} + ${s.A * s.C} = ${n}.` : `${plural(n, 'cell')} on both sides.`;
      return `<h4>One cell, two addresses</h4>
<p>Each cell of the grid is one element. The two sides of the law are two ways of writing its address. Pick a cell.</p>
<div class="bar">${Object.keys(L.LAWS).map(k => button(k, k === law, `data-act="law:${k}"`)).join('')}</div>
<div class="bar">${L.LAWS[law].uses.split('').map(v => stepper(v, s[v], 0, 3)).join(' &nbsp; ')}</div>
${table}
<div aria-live="polite">${chosen ? `<div class="table"><table><tr><th>in ${lhs}</th><th>in ${rhs}</th></tr><tr><td><code>${col.left(a)}</code></td><td><code>${col.right(a)}</code></td></tr></table></div>
<p>Round trip: <code>${col.left(a)}</code> → <code>${col.right(a)}</code> → <code>${col.left(a)}</code> <span class="ok">✓ back home</span></p>` : `<p>${why}</p>`}<p>${count}</p></div>`;
    }, d => {
      if (d.cell) return void (pick = d.cell.split(',').map(Number));
      if (d.act.startsWith('law:')) { law = d.act.slice(4); pick = [0, 0]; } else step(s, d.act);
    });
  });

  register('x5_2-unfold', root => {
    const MAX = 6, sup = n => String(n).replace(/\d/g, d => '⁰¹²³⁴⁵⁶⁷⁸⁹'[d]);
    const term = i => (i === 0 ? '1' : i === 1 ? 'A' : 'A' + sup(i));
    const s = { A: 2 };
    let n = 2, mine = [1, 2, 1], endless = false;
    const letter = i => 'a' + L.sub(i), show = l => `[${l.map(letter).join(', ')}]`;
    mount(root, () => {
      const k = s.A;
      const eq = `L ≅ ${n === 0 ? 'L' : Array.from({ length: n }, (_, i) => term(i)).join(' + ') + ` + ${term(n)} × L`}`;
      const rows = Array.from({ length: n }, (_, i) => {
        const c = L.lists(k, i), some = L.take(L.listsOf(k, i), 6).map(show), here = !endless && mine.length === i;
        return `<tr><td class="${here ? 'hot' : ''}">${term(i)}</td><td>${i}</td><td>${c}</td><td>${c ? chips(some) : '<em>none</em>'}${c > 6n ? ` and ${c - 6n} more` : ''}</td></tr>`;
      }).join('');
      const rest = `<tr><td class="${endless || mine.length >= n ? 'hot' : ''}">${n === 0 ? 'L' : `${term(n)} × L`}</td><td>${n} or more</td><td>${k === 0 ? (n === 0 ? 1 : 0) : '∞'}</td><td>${k === 0 && n > 0 ? 'Nothing is left over.' : n === 0 ? 'Everything: no substitution yet.' : `${plural(n, 'element')}, then any list. Not sorted by length yet.`}</td></tr>`;
      const total = L.shorter(k, n), f = L.formula(k);
      const compare = k === 0 ? `With no letters, the only list is the empty one. The formula 1/(1 − 0) = 1 is right here${n ? ', and it is reached after one step' : ''}. This is the only size inside the range |a| &lt; 1.`
        : k === 1 ? 'With one letter there is one list of each length, so the total grows by 1 per step, for ever. The formula 1/(1 − 1) divides by zero.'
        : `The totals grow without bound. The formula 1/(1 − ${k}) = ${f} is not a number of lists. As a <em>count</em>, the formula is nonsense here. The left column of the table is still right.`;
      const where = endless ? `The endless sequence a₁, a₁, a₁, … is always in the last row: after any number of steps there is still something left of it. If a solution of the equation contains such elements, no term of the sum ever catches them.`
        : mine.length < n ? `Your list has length ${mine.length}, so it is ${L.lists(k, mine.length) === 1n ? 'the only one' : `one of the ${L.lists(k, mine.length)}`} in the row ${term(mine.length)}. More substitution will not move it again.`
        : `Your list has length ${mine.length}, so it is still in the last row${n ? `: ${plural(n, 'element')} taken off, and the rest is ${show(mine.slice(n))}` : ''}. It gets its own row after ${plural(mine.length + 1 - n, 'more step')}.`;
      return `<h4>Unfold the list equation</h4>
<p>Start with L ≅ 1 + A × L and keep replacing the L on the right by the whole right-hand side.</p>
<div class="bar">${button('Substitute once more', null, `data-act="more"${n >= MAX ? ' disabled' : ''}`)}${button('Undo one step', null, `data-act="less"${n <= 0 ? ' disabled' : ''}`)}${stepper('A', k, 0, 3)}</div>
<p aria-live="polite">After ${plural(n, 'step')}: <b>${eq}</b>${n >= MAX ? ' (the tool stops here, the mathematics does not)' : ''}</p>
<div class="table"><table><tr><th>Term</th><th>Length</th><th>How many</th><th>Which lists</th></tr>${rows}${rest}</table></div>
<p>Lists already sorted by length: <b>${total}</b>. ${compare}</p>
<div class="bar"><span>Your list: <code>${endless ? '[a₁, a₁, a₁, …]' : show(mine)}</code></span>${Array.from({ length: k }, (_, i) => button(`add ${letter(i + 1)}`, null, `data-act="add:${i + 1}"${mine.length >= MAX || endless ? ' disabled' : ''}`)).join('')}${button('Empty it', null, 'data-act="clear"')}${k ? button('Endless a₁, a₁, …', endless, 'data-act="endless"') : ''}</div>
<p aria-live="polite">${where}</p>`;
    }, d => {
      if (d.act === 'more') n++;
      else if (d.act === 'less') n--;
      else if (d.act === 'clear') { mine = []; endless = false; }
      else if (d.act === 'endless') endless = !endless;
      else if (d.act.startsWith('add:')) mine = [...mine, +d.act.slice(4)];
      else { step(s, d.act); mine = mine.filter(x => x <= s.A); if (!s.A) endless = false; }
    });
  });

  register('x5_2-sign', (root, items) => {
    const names = { iso: 'Isomorphic', logic: 'Only equally true', no: 'Neither' };
    let i = 0, answer = null, right = 0;
    mount(root, () => {
      if (i === items.length) return `<h4>How alike are they?</h4><p>You got ${right} of ${items.length}.${right === items.length ? '' : ' For the ones you missed, put both sides into the type calculator and compare.'}</p><div class="bar">${button('Start again', null, 'data-act="reset"')}</div>`;
      const q = items[i];
      return `<div class="quiz"><h4>How alike are they? (${i + 1} of ${items.length})</h4>
<p><b>Isomorphic</b>: functions both ways, and both round trips are identities. <b>Only equally true</b>: functions both ways, but no isomorphism in general. <b>Neither</b>: in general not even functions both ways. A, B and C stand for any types.</p>
<blockquote>${q.left} &nbsp;and&nbsp; ${q.right}</blockquote>
<div class="bar">${Object.entries(names).map(([k, n]) => button(n, answer === k, `data-act="say:${k}"${answer ? ' disabled' : ''}`)).join('')}</div>
<div aria-live="polite">${answer ? `<p>${verdict(answer === q.answer, answer === q.answer ? 'Right.' : `It is “${names[q.answer]}”.`)} ${q.why}</p><div class="bar">${button(i + 1 < items.length ? 'Next' : 'See result', null, 'data-act="next"')}</div>` : ''}</div></div>`;
    }, d => {
      if (d.act === 'reset') { i = right = 0; answer = null; }
      else if (d.act === 'next') { answer = null; i++; }
      else { answer = d.act.slice(4); if (answer === items[i].answer) right++; }
    });
  });
})();
