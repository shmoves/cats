// Lecture 6.2. CatsLogic6_2 is pure and tested in test/6.2.test.mjs; the rest draws it.
window.CatsLogic6_2 = (() => {
  /* ---------- Refactoring with and without effects ---------- */

  // Every kind of f gets a world to act on: what it prints, and a counter.
  const KINDS = {
    pure: { name: 'only computes', code: 'def f(n):\n    return n + n // 5', call: (n, w) => { w.calls++; return n + Math.floor(n / 5); } },
    prints: { name: 'also prints', code: 'def f(n):\n    print("f got", n)\n    return n + n // 5', call: (n, w) => { w.calls++; w.out.push(`f got ${n}`); return n + Math.floor(n / 5); } },
    counts: { name: 'uses a counter', code: 'counter = 0\ndef f(n):\n    global counter\n    counter = counter + 1\n    return n + counter', call: (n, w) => { w.calls++; return n + ++w.counter; } },
    fails: { name: 'never gives a result', code: 'def f(n):\n    raise ValueError(n)', call: (n, w) => { w.calls++; throw new Error(`ValueError: ${n}`); } },
  };
  const STEPS = {
    inline: { name: 'Inline a stored result', before: 't = f(10)\nresult = t + t', after: 'result = f(10) + f(10)',
      run: [f => { const t = f(10); return t + t; }, f => f(10) + f(10)] },
    drop: { name: 'Delete an unused result', before: 't = f(10)\nresult = 7', after: 'result = 7',
      run: [f => { f(10); return 7; }, () => 7] },
    swap: { name: 'Swap two lines', before: 'a = f(10)\nb = f(20)\nresult = b - a', after: 'b = f(20)\na = f(10)\nresult = b - a',
      run: [f => { const a = f(10), b = f(20); return b - a; }, f => { const b = f(20), a = f(10); return b - a; }] },
    macro: { name: 'Turn a function into a macro', before: 'def square(x):\n    return x * x\nresult = square(f(10))', after: '# square(x) pasted as text\nresult = f(10) * f(10)',
      run: [f => { const x = f(10); return x * x; }, f => f(10) * f(10)] },
  };
  const behave = (kind, step, side) => {
    const w = { out: [], counter: 0, calls: 0 };
    let result = null, error = null;
    try { result = STEPS[step].run[side](n => KINDS[kind].call(n, w)); } catch (e) { error = e.message; }
    return { ...w, result, error };
  };
  const differences = (p, q) => [
    ...(p.error !== q.error ? ['error'] : []), ...(p.result !== q.result ? ['result'] : []),
    ...(p.out.join('\n') !== q.out.join('\n') ? ['output'] : []), ...(p.counter !== q.counter ? ['counter'] : [])];

  /* ---------- Equational reasoning ---------- */

  // A term is an atom (string) or [constructor, ...subterms]. Functions and values never mix.
  const isFn = t => (Array.isArray(t) ? t[0] === 'map' || t[0] === 'comp' : ['id', 'f', 'g'].includes(t));
  const same = (s, t) => JSON.stringify(s) === JSON.stringify(t);
  const size = t => (Array.isArray(t) ? t.slice(1).reduce((n, s) => n + size(s), 1) : 1);
  const show = t => {
    if (!Array.isArray(t)) return t;
    const [k, a, b] = t, par = s => (Array.isArray(s) ? `(${show(s)})` : s);
    if (k === 'some' || k === 'map') return `${k} ${par(a)}`;
    if (k === 'comp') return [a, b].map(s => (Array.isArray(s) && s[0] === 'comp' ? par(s) : show(s))).join(' ∘ ');
    return `${Array.isArray(a) && a[0] === 'comp' ? par(a) : show(a)} ${par(b)}`;
  };
  const EQUATIONS = [
    { name: 'map, line 1', l: ['app', ['map', '?f'], 'none'], r: 'none' },
    { name: 'map, line 2', l: ['app', ['map', '?f'], ['some', '?x']], r: ['some', ['app', '?f', '?x']] },
    { name: 'id', l: ['app', 'id', '?x'], r: '?x' },
    { name: '∘', l: ['app', ['comp', '?g', '?f'], '?x'], r: ['app', '?g', ['app', '?f', '?x']] },
  ];
  const showPattern = p => show(p).replaceAll('?', '');
  const match = (p, t, env = {}) => {
    if (typeof p === 'string' && p[0] === '?') {
      if (isFn(t) !== (p !== '?x')) return null;
      if (p in env) return same(env[p], t) ? env : null;
      return { ...env, [p]: t };
    }
    if (!Array.isArray(p) || !Array.isArray(t)) return p === t ? env : null;
    if (p.length !== t.length || p[0] !== t[0]) return null;
    for (let i = 1; i < p.length && env; i++) env = match(p[i], t[i], env);
    return env;
  };
  const fill = (p, env) => (Array.isArray(p) ? [p[0], ...p.slice(1).map(q => fill(q, env))] : env[p] ?? p);
  const vars = p => (Array.isArray(p) ? p.slice(1).flatMap(vars) : p[0] === '?' ? [p] : []);
  // Reading equation e backwards is impossible if its right side does not fix all variables.
  const undetermined = (e, back) => back && vars(e.l).some(v => !vars(e.r).includes(v));
  const LIMIT = 13;
  function moves(t, e, back, limit = LIMIT) {
    if (undetermined(e, back)) return [];
    const [from, to] = back ? [e.r, e.l] : [e.l, e.r], out = [];
    const walk = (s, rebuild) => {
      const env = match(from, s);
      if (env) { const part = fill(to, env), whole = rebuild(part); if (size(whole) <= limit) out.push({ at: s, part, whole }); }
      if (Array.isArray(s)) for (let i = 1; i < s.length; i++) walk(s[i], u => rebuild(s.map((v, j) => (j === i ? u : v))));
    };
    walk(t, u => u);
    return out;
  }
  const map = (f, t) => ['app', ['map', f], t], gf = ['comp', 'g', 'f'], twice = ['comp', ['map', 'g'], ['map', 'f']], someX = ['some', 'x'];
  const GOALS = [
    { name: 'Identity, none', l: map('id', 'none'), r: ['app', 'id', 'none'] },
    { name: 'Identity, some x', l: map('id', someX), r: ['app', 'id', someX] },
    { name: 'Composition, none', l: map(gf, 'none'), r: ['app', twice, 'none'] },
    { name: 'Composition, some x', l: map(gf, someX), r: ['app', twice, someX] },
  ];

  /* ---------- Candidates for map on lists ---------- */

  // A function between types carries the names of its types, because one candidate looks at them.
  const num = { from: 'Nat', to: 'Nat', run: n => n }, f = { from: 'Nat', to: 'String', run: n => '★'.repeat(n) }, g = { from: 'String', to: 'Nat', run: s => s.length + 1 };
  const after = (q, p) => ({ from: p.from, to: q.to, run: x => q.run(p.run(x)) });
  const CANDIDATES = {
    'Apply to each': { map: (h, xs) => xs.map(h.run), code: 'map h xs = apply h to every element',
      why: 'This is the real one. Both laws hold for every list. The proof by induction is below.' },
    'Reverse as well': { map: (h, xs) => xs.map(h.run).reverse(), code: 'map h xs = apply h to every element, then reverse the list',
      why: 'One use reverses the list. So mapping id is not the identity, and mapping twice reverses twice, which is not the same as reversing once.' },
    'Forget everything': { map: () => [], code: 'map h xs = []',
      why: 'Forgetting once or twice is the same, so composition holds for every list. But mapping id loses the list. The composition law alone does not make a functor.' },
    'Drop the first': { map: (h, xs) => xs.slice(1).map(h.run), code: 'map h xs = drop the first element, apply h to the rest',
      why: 'Two maps drop two elements, one map of the composite drops one.' },
    'Write each twice': { map: (h, xs) => xs.flatMap(x => [h.run(x), h.run(x)]), code: 'map h xs = apply h to every element, writing each result twice',
      why: 'One map makes the list twice as long, two maps make it four times as long.' },
    'Look at the types': { map: (h, xs) => (h.from === h.to ? xs.map(h.run) : []), code: 'map h xs = apply h to every element if h goes from a type to itself, otherwise []',
      why: 'id and g ∘ f both go from Nat to Nat, so they are treated properly. But f alone goes from Nat to String and loses everything. The identity law holds for every list, and composition fails. Such a map is not parametric: it asks which types it was given.' },
  };
  const sameList = (a, b) => a.length === b.length && a.every((x, i) => x === b[i]);
  function laws(name, xs) {
    const m = CANDIDATES[name].map, id = m(num, xs), ys = m(f, xs), two = m(g, ys), one = m(after(g, f), xs);
    return { id, ys, two, one, idOk: sameList(id, xs), compOk: sameList(one, two) };
  }
  // All lists of numbers below k with at most max elements, shortest first.
  const lists = (max, k) => {
    const out = [[]];
    for (let i = 0; i < out.length; i++) if (out[i].length < max) for (let n = 0; n < k; n++) out.push([...out[i], n]);
    return out;
  };
  const counterexample = (name, law) => { for (const xs of lists(3, 3)) if (!laws(name, xs)[law]) return xs; return null; };

  /* ---------- A function as a container that is filled on demand ---------- */

  const MAPS = { '+ 1': n => n + 1, '× 2': n => n * 2 };
  function makeLazy() {
    const s = { layers: [], remember: false, tables: [new Map()], calls: 0 };
    const ask = (n, k = s.layers.length) => {
      if (s.remember && s.tables[k].has(n)) return s.tables[k].get(n);
      const v = k === 0 ? n * n : MAPS[s.layers[k - 1]](ask(n, k - 1));
      s.calls++;
      if (s.remember) s.tables[k].set(n, v);
      return v;
    };
    return Object.assign(s, { ask,
      map: h => { s.layers.push(h); s.tables.push(new Map()); },
      setRemember: on => { s.remember = on; s.tables = s.tables.map(() => new Map()); },
      stored: () => s.tables.at(-1),
      formula: () => s.layers.reduce((e, h) => `(${e}) ${h}`, 'n × n') });
  }

  return { KINDS, STEPS, behave, differences, show, showPattern, same, size, EQUATIONS, GOALS, moves, undetermined, CANDIDATES, laws, counterexample, lists, makeLazy };
})();

(() => {
  const L = window.CatsLogic6_2, { register, mount, button, verdict, list } = window.CatsUI;
  const code = s => `<code>${s}</code>`;
  const pre = s => `<pre tabindex="0"><code>${s.replaceAll('<', '&lt;')}</code></pre>`;

  register('x6_2-effects', root => {
    let kind = 'pure', step = 'inline';
    const WHY = {
      pure: { inline: 'f(10) is just another way to write 12. It may be written once or twice. (The second version does the work twice, so it can be slower. The answer is the same.)',
        drop: 'Nobody uses the number, and producing it left no trace, so nothing is missed.',
        swap: 'Neither call can notice the other one, so their order cannot matter.',
        macro: 'Pasting f(10) twice instead of the number 12 changes nothing, because f(10) is always 12.' },
      prints: { inline: 'The number is the same. But a call now also means “print a line”, and there are two calls instead of one.',
        drop: 'The number was unused, the printing was not. Deleting the line deletes the output.',
        swap: 'The numbers are the same, and the lines come out in the other order.',
        macro: 'The macro pastes the text f(10) twice, so f runs twice. The function square received one finished number.' },
      counts: { inline: 'The two calls f(10) return different numbers. Not even the equation f(10) = f(10) is true here, so there is nothing to replace.',
        drop: 'The result is the same this time, but the counter is left at a different value. The next caller of f will notice.',
        swap: 'Whoever comes first gets the lower number. Both results change with the order.',
        macro: 'square(f(10)) squares one number. The pasted version multiplies two different numbers.' },
      fails: { inline: 'Both versions stop at the first call, with the same error. This effect survives being written twice.',
        drop: 'The first version never gets to the 7. The second does. So “it always has a result” (total) matters as well as “it does nothing else”.',
        swap: 'Both stop, but with a different error, because a different call comes first.',
        macro: 'Both versions stop at the first call to f, with the same error.' },
    };
    const NAMES = { error: 'the error', result: 'the result', output: 'the printed lines', counter: 'the final counter' };
    mount(root, () => {
      const [p, q] = [0, 1].map(s => L.behave(kind, step, s)), diff = L.differences(p, q), S = L.STEPS[step];
      const bad = d => (diff.includes(d) ? ' class="clash"' : '');
      const row = (label, d, get) => `<tr><th scope="row">${label}</th><td${bad(d)}>${get(p)}</td><td${bad(d)}>${get(q)}</td></tr>`;
      return `<h4>Is this step safe?</h4>
<p>Choose what f does and which step you want to take. The code is Python. Both versions are run, and everything one could observe is compared.</p>
<div class="bar"><b>f</b> ${Object.entries(L.KINDS).map(([k, v]) => button(v.name, k === kind, `data-act="kind:${k}"`)).join('')}</div>
<div class="bar"><b>Step</b> ${Object.entries(L.STEPS).map(([k, v]) => button(v.name, k === step, `data-act="step:${k}"`)).join('')}</div>
${pre(L.KINDS[kind].code)}
<div class="pair"><div><b>Before</b>${pre(S.before)}</div><div><b>After</b>${pre(S.after)}</div></div>
<div class="table"><table><tr><th></th><th>Before</th><th>After</th></tr>
${row('Result', p.error !== q.error ? 'error' : 'result', b => (b.error ? `none, stopped with ${code(b.error)}` : b.result))}
${row('Printed', 'output', b => b.out.map(code).join('<br>') || 'nothing')}
${kind === 'counts' ? row('Counter at the end', 'counter', b => b.counter) : ''}
<tr><th scope="row">Calls of f (cost only)</th><td>${p.calls}</td><td>${q.calls}</td></tr></table></div>
<p aria-live="polite">${verdict(!diff.length, diff.length ? `<b>The step changed the program:</b> ${list(diff.map(d => NAMES[d]))}.` : `<b>No observable difference.</b>`)} ${WHY[kind][step]}</p>`;
    }, d => { const [k, v] = d.act.split(':'); if (k === 'kind') kind = v; else step = v; });
  });

  register('x6_2-rewrite', root => {
    let goal, chain, eq, back;
    const load = i => { goal = i; chain = [[], []]; eq = 1; back = false; };
    load(1);
    const now = s => chain[s].at(-1)?.whole ?? [L.GOALS[goal].l, L.GOALS[goal].r][s];
    const reason = (st, flip) => `${st.back !== flip ? 'refactor' : 'inline'}, ${L.EQUATIONS[st.eq].name}`;
    mount(root, () => {
      const G = L.GOALS[goal], E = L.EQUATIONS[eq], stuck = L.undetermined(E, back), done = L.same(now(0), now(1));
      const [from, to] = back ? [E.r, E.l] : [E.l, E.r];
      const side = s => {
        const ms = L.moves(now(s), E, back), hidden = L.moves(now(s), E, back, Infinity).length > ms.length;
        return `<div><b>${s ? 'Right' : 'Left'} side now</b>${pre(L.show(now(s)))}
<div class="bar">${ms.map((m, i) => button(`${L.show(m.at)} ⇒ ${L.show(m.part)}`, null, `data-act="go:${s}:${i}" aria-label="on the ${s ? 'right' : 'left'} side, replace ${L.show(m.at)} by ${L.show(m.part)}"`)).join('') || (hidden ? '' : '<span>No place to use the chosen equation here.</span>')}${hidden ? '<span>Some steps are left out, because the expression would become too long for this tool.</span>' : ''}</div>
<div class="bar">${chain[s].length ? button('Undo last step on this side', null, `data-act="undo:${s}"`) : ''}</div></div>`;
      };
      let proof = '';
      if (done) {
        const rows = [[L.show(G.l), 'left side of the claim'], ...chain[0].map(st => [L.show(st.whole), reason(st, false)])];
        const r = chain[1], terms = [G.r, ...r.map(st => st.whole)];
        for (let i = r.length - 1; i >= 0; i--) rows.push([L.show(terms[i]), reason(r[i], true)]);
        proof = `<p><b class="ok">The two sides meet. That is a proof.</b> Read as one chain, from left to right:</p><div class="table"><table><tr><th>Expression</th><th>Why it equals the one above</th></tr>${rows.map(([t, w], i) => `<tr><td>${code((i ? '= ' : '') + t)}</td><td>${w}</td></tr>`).join('')}</table></div>
${r.length ? '<p>Your steps on the right side appear in reverse order and in the other direction. What you did there as inlining is refactoring when read from the left, and the other way round.</p>' : '<p>You worked from the left side only, so the chain has exactly the steps you took.</p>'}`;
      }
      return `<h4>Prove it by replacing equals with equals</h4>
<p>Pick an equation and a direction. The buttons under each side show the places where it can be used. Change either side until both are the same.</p>
<div class="bar">${L.GOALS.map((g, i) => button(g.name, i === goal, `data-act="goal:${i}"`)).join('')}</div>
<p>Claim: ${code(`${L.show(G.l)} = ${L.show(G.r)}`)}</p>
<div class="bar">${L.EQUATIONS.map((e, i) => button(`${L.showPattern(e.l)} = ${L.showPattern(e.r)}`, i === eq, `data-act="eq:${i}"`)).join('')}</div>
<div class="bar">${button('Left to right (inline)', !back, 'data-act="dir:0"')}${button('Right to left (refactor)', back, 'data-act="dir:1"')}</div>
<p>${stuck ? `Read this way, the equation replaces ${code('none')} by ${code('map f none')}. But ${code('none')} does not tell you which ${code('f')} to write. The step is allowed for any f, and you would have to choose one, so this tool does not offer it. You can always get the same effect by working on the other side instead.` : `You are replacing ${code(L.showPattern(from))} by ${code(L.showPattern(to))}. The letters f, g, x stand for anything of the right type.`}</p>
<div class="cols" style="grid-template-columns:repeat(auto-fit,minmax(min(100%,15rem),1fr))">${side(0)}${side(1)}</div>
<div aria-live="polite">${done ? proof : `<p>Not there yet: ${code(L.show(now(0)))} and ${code(L.show(now(1)))} are still different expressions.${Math.max(L.size(now(0)), L.size(now(1))) > 8 ? ' They are getting long. Refactoring can go on for ever; try inlining on both sides.' : ''}</p>`}</div>
<div class="bar">${button('Start again', null, 'data-act="reset"')}</div>`;
    }, d => {
      const [k, a, b] = d.act.split(':');
      if (k === 'goal') load(+a);
      else if (k === 'eq') eq = +a;
      else if (k === 'dir') back = a === '1';
      else if (k === 'undo') chain[a].pop();
      else if (k === 'reset') load(goal);
      else { const m = L.moves(now(+a), L.EQUATIONS[eq], back)[b]; chain[a].push({ eq, back, whole: m.whole }); }
    });
  });

  register('x6_2-laws', root => {
    let which = 'Reverse as well', xs = [1, 2, 3];
    const lst = ys => code(`[${ys.map(y => (typeof y === 'string' ? `"${y}"` : y)).join(', ')}]`);
    mount(root, () => {
      const c = L.CANDIDATES[which], r = L.laws(which, xs);
      const say = (ok, law, name) => {
        const other = L.counterexample(which, law);
        return verdict(ok, `<b>${name}:</b> ${!ok ? 'fails for this list. One failure is enough, so this is not a functor.' : other ? `holds for this list, but that is luck. It fails for ${lst(other)}.` : 'holds for this list, and for every other.'}`);
      };
      return `<h4>Right type, but is it a functor?</h4>
<p>Each candidate has the type (A → B) → List A → List B. Change the list and watch the two laws. The functions are f : Nat → String, which writes n stars, and g : String → Nat, which gives the length plus one.</p>
<div class="bar">${Object.keys(L.CANDIDATES).map(k => button(k, k === which, `data-act="pick:${k}"`)).join('')}</div>
<p>${code(c.code)}</p>
<div class="bar"><b>xs</b> = ${lst(xs)} ${[0, 1, 2, 3].map(n => button(`add ${n}`, null, `data-act="add:${n}"${xs.length > 4 ? ' disabled' : ''}`)).join('')}${button('remove last', null, `data-act="pop"${xs.length ? '' : ' disabled'}`)}</div>
<div class="table"><table>
<tr><th>Expression</th><th>Value</th></tr>
<tr><td>${code('xs')}</td><td>${lst(xs)}</td></tr>
<tr><td>${code('map id xs')}</td><td class="${r.idOk ? '' : 'clash'}">${lst(r.id)}</td></tr>
<tr><td>${code('map f xs')}</td><td>${lst(r.ys)}</td></tr>
<tr><td>${code('map g (map f xs)')}</td><td class="${r.compOk ? '' : 'clash'}">${lst(r.two)}</td></tr>
<tr><td>${code('map (g ∘ f) xs')}</td><td class="${r.compOk ? '' : 'clash'}">${lst(r.one)}</td></tr></table></div>
<ul class="checks" aria-live="polite"><li>${say(r.idOk, 'idOk', 'Identity')}</li><li>${say(r.compOk, 'compOk', 'Composition')}</li></ul>
<p>${c.why}</p>`;
    }, d => {
      const [k, a] = d.act.split(':');
      if (k === 'pick') which = a; else if (k === 'pop') xs = xs.slice(0, -1); else if (xs.length < 5) xs = [...xs, +a];
    });
  });

  register('x6_2-lazy', root => {
    let s, last, note;
    const reset = () => { s = L.makeLazy(); last = null; note = 'Nothing has been computed yet. The container holds a rule, not numbers.'; };
    reset();
    mount(root, () => {
      const table = s.stored();
      const cell = n => (table.has(n) ? table.get(n) : last?.n === n ? last.v : '?');
      return `<h4>A container that is a function</h4>
<p>This container has one position for every natural number (six are shown), and position n holds n × n. Click a position to look inside. Map a function over the container and see when the work happens.</p>
<div class="table"><table class="grid-table"><tr>${[0, 1, 2, 3, 4, 5].map(n => `<th scope="col">${n}</th>`).join('')}</tr><tr>${[0, 1, 2, 3, 4, 5].map(n => `<td>${button(cell(n), null, `data-cell="${n}" aria-label="position ${n}, ${cell(n) === '?' ? 'not known' : 'value ' + cell(n)}"`)}</td>`).join('')}</tr></table></div>
<div class="bar">${button('map (+ 1)', null, `data-act="map:+ 1"${s.layers.length > 3 ? ' disabled' : ''}`)}${button('map (× 2)', null, `data-act="map:× 2"${s.layers.length > 3 ? ' disabled' : ''}`)}${button('Remember answers', s.remember, 'data-act="remember"')}${button('Start again', null, 'data-act="reset"')}</div>
<p>Rule inside the box: ${code(`n ↦ ${s.formula()}`)}. Function calls so far: <b>${s.calls}</b>.</p>
<p aria-live="polite">${note}${s.layers.length > 3 ? ' (Four maps are enough for this demonstration.)' : ''}</p>`;
    }, d => {
      if (d.cell) {
        const n = +d.cell, had = s.stored().has(n), before = s.calls, repeat = last?.n === n, v = s.ask(n), k = s.calls - before;
        last = { n, v };
        note = had ? `Position ${n} was in the table: ${v}, with no calls. The function has become data.`
          : `Position ${n} was computed just now: ${v}, using ${k} call${k > 1 ? 's' : ''}.${s.remember ? (k < s.layers.length + 1 ? ' Part of the work was still in the table from before the last map.' : ' It is now in the table; ask again and see.') : repeat ? ' You asked for it a moment ago, and it was computed again. The value is the same, as it must be for a pure function; only the work is repeated.' : ' It is not stored.'}`;
      } else if (d.act === 'reset') reset();
      else if (d.act === 'remember') {
        s.setRemember(!s.remember); last = null;
        note = s.remember ? 'From now on, every answer goes into a table (memoisation). The values will not change, only the number of calls.' : 'The table is thrown away. Nothing is lost but time: the rule can produce every value again.';
      } else {
        s.map(d.act.slice(4)); last = null;
        note = `Mapping made no calls. The new function joined the rule and waits until somebody asks, although it now applies to infinitely many positions.`;
      }
    });
  });
})();
