// Interactive parts of lecture 10.1. CatsLogic10_1 is pure and tested in test/10.1.test.mjs.
window.CatsLogic10_1 = (() => {
  /* ---------- Anatomy of the fish: one recipe, four monads ---------- */

  // An Option is [] or [v]. An Except is {ok} or {err}. A Logged is {v, s}. A List is an array.
  const num = String, par = t => (/^[a-z]+ /.test(t) ? `(${t})` : t);
  const MONADS = {
    Option: {
      type: b => `Option ${b}`, inputs: [0, 1, 4, 8, 12],
      ret: v => [v], map: (f, m) => m.map(f), join: mm => (mm.length ? mm[0] : []),
      show: (m, inner = num) => (m.length ? `some ${par(inner(m[0]))}` : 'none'),
      funs: {
        half: { code: 'n / 2 if n is even, otherwise none', run: n => (n % 2 ? [] : [n / 2]) },
        pred: { code: 'n - 1 if n is not 0, otherwise none', run: n => (n ? [n - 1] : []) },
        twelveOver: { code: '12 / n if n divides 12, otherwise none', run: n => (n && 12 % n === 0 ? [12 / n] : []) },
        ret: { code: 'some n', run: n => [n] },
      },
      story: (fa, mapped) => (!fa.length ? ['f has no result.', 'There is nothing inside, so map has nothing to apply g to. The function g is never called.', 'none stays none. This is the short circuit.']
        : !mapped[0].length ? ['f has a result.', 'g was called, and it has no result. Now there is a none inside a some.', 'some none becomes none. The caller cannot see which of the two functions gave up.']
          : ['f has a result.', 'g was called on it and has a result too, so there are two layers of some.', 'Two layers of some become one.']),
    },
    Except: {
      type: b => `Except String ${b}`, inputs: [0, 1, 4, 8, 12],
      ret: v => ({ ok: v }), map: (f, m) => ('ok' in m ? { ok: f(m.ok) } : m), join: mm => ('ok' in mm ? mm.ok : mm),
      show: (m, inner = num) => ('ok' in m ? `ok ${par(inner(m.ok))}` : `error "${m.err}"`),
      funs: {
        half: { code: 'n / 2 if n is even, otherwise an error', run: n => (n % 2 ? { err: `half: ${n} is odd` } : { ok: n / 2 }) },
        pred: { code: 'n - 1 if n is not 0, otherwise an error', run: n => (n ? { ok: n - 1 } : { err: 'pred: nothing before 0' }) },
        twelveOver: { code: '12 / n if n divides 12, otherwise an error', run: n => (n && 12 % n === 0 ? { ok: 12 / n } : { err: `twelveOver: ${n} does not divide 12` }) },
        ret: { code: 'ok n', run: n => ({ ok: n }) },
      },
      story: (fa, mapped) => (!('ok' in fa) ? ['f failed, and says why.', 'There is no value inside, so g is never called. The message stays as it is.', 'There is only one layer to begin with. The message of f is the final result.']
        : !('ok' in mapped.ok) ? ['f succeeded.', 'g was called and failed. Its error sits inside an ok.', 'The outer ok is dropped, and the message of g is the final result. Unlike with Option, the caller can tell who failed.']
          : ['f succeeded.', 'g was called and succeeded, so there are two layers of ok.', 'Two layers of ok become one.']),
    },
    Logged: {
      type: b => `Logged ${b}`, inputs: [0, 1, 4, 8, 12],
      ret: v => ({ v, s: '' }), map: (f, m) => ({ v: f(m.v), s: m.s }), join: mm => ({ v: mm.v.v, s: mm.s + mm.v.s }),
      show: (m, inner = num) => `(${inner(m.v)}, "${m.s}")`,
      funs: {
        double: { code: '(2 * n, "double ")', run: n => ({ v: 2 * n, s: 'double ' }) },
        addOne: { code: '(n + 1, "addOne ")', run: n => ({ v: n + 1, s: 'addOne ' }) },
        square: { code: '(n * n, "square ")', run: n => ({ v: n * n, s: 'square ' }) },
        ret: { code: '(n, "")', run: n => ({ v: n, s: '' }) },
      },
      story: () => ['f returns a value and its own message.', 'g is applied to the value. Its message arrives inside, and the message of f stays outside. So the later message stands further left.', 'The two messages are joined, the outer one first, because it was written first.'],
    },
    List: {
      type: b => `List ${b}`, inputs: [0, 1, 2, 3],
      ret: v => [v], map: (f, m) => m.map(f), join: mm => mm.flat(),
      show: (m, inner = num) => `[${m.map(v => inner(v)).join(', ')}]`,
      funs: {
        around: { code: '[n - 1, n + 1]', run: n => [n - 1, n + 1] },
        below: { code: '[0, 1, …, n - 1]', run: n => Array.from({ length: Math.max(0, n) }, (_, i) => i) },
        twice: { code: '[n, n]', run: n => [n, n] },
        ret: { code: '[n]', run: n => [n] },
      },
      story: (fa, mapped) => [`f returns ${fa.length === 1 ? 'one result' : `${fa.length || 'no'} results`}.`,
        fa.length ? `g is called ${fa.length === 1 ? 'once' : `${fa.length} times, once for each result`}. Every call returns a whole list, so we have a list of lists.` : 'There is nothing inside, so g is never called.',
        mapped.length ? `The inner brackets go away.${mapped.some(l => !l.length) ? ' An empty inner list leaves no trace.' : ''}` : 'An empty list of lists becomes an empty list.'],
    },
  };
  const anatomy = (name, f, g, x) => {
    const M = MONADS[name], fa = M.funs[f].run(x), mapped = M.map(M.funs[g].run, fa), out = M.join(mapped);
    return { fa, mapped, out, text: { fa: M.show(fa), mapped: M.show(mapped, m => M.show(m)), out: M.show(out) }, story: M.story(fa, mapped) };
  };

  /* ---------- State: threading ---------- */

  const STEPS = {
    ticket: { code: 'ticket', py: 'counter += 1; # = counter', run: s => [s + 1, s + 1] },
    get: { code: 'get', py: '# = counter', run: s => [s, s] },
    set: { code: 'set 10', py: 'counter = 10', run: () => [null, 10] },
    ret: { code: 'ret 7', py: '# = 7', run: s => [7, s] },
  };
  // wiring 'new': every step gets the state its predecessor left. 'old': every step gets the first state.
  const thread = (steps, s0, wiring) => {
    let s = s0;
    const rows = steps.map(k => {
      const given = wiring === 'old' ? s0 : s, [value, after] = STEPS[k].run(given);
      s = after;
      return { step: k, given, value, after };
    });
    return { rows, result: rows.reduce((n, r) => n + (r.value ?? 0), 0), final: s };
  };
  const programs = (steps, s0, wiring) => {
    const v = steps.map((k, i) => (STEPS[k].run(0)[0] === null ? '_' : 'xyz'[i])), sum = v.filter(n => n !== '_').join(' + ') || '0', S = i => 's' + '₀₁₂₃'[i];
    return {
      do: ['do', ...steps.map((k, i) => (v[i] === '_' ? `  ${STEPS[k].code}` : `  let ${v[i]} ← ${STEPS[k].code}`)), `  return ${sum}`].join('\n'),
      bind: [...steps.map((k, i) => `bind ${k === 'ticket' || k === 'get' ? STEPS[k].code : `(${STEPS[k].code})`} fun ${v[i]} =>`), `ret (${sum})`].join('\n'),
      hand: ['fun s₀ =>', ...steps.map((k, i) => `  let (${v[i]}, ${S(i + 1)}) := ${STEPS[k].code} ${wiring === 'old' ? S(0) : S(i)}`), `  (${sum}, ${S(steps.length)})`].join('\n'),
      global: [`counter = ${s0}`, ...steps.map((k, i) => STEPS[k].py.replace('#', v[i])), `result = ${sum}`].join('\n'),
    };
  };

  /* ---------- Laws of join on lists ---------- */

  const JOINS = {
    concat: { name: 'join them end to end', run: xss => xss.flat() },
    strict: { name: 'end to end, but [] if some part is empty', run: xss => (xss.some(xs => !xs.length) ? [] : xss.flat()) },
    first: { name: 'keep only the first part', run: xss => xss[0] ?? [] },
    reversed: { name: 'end to end, last part first', run: xss => [...xss].reverse().flat() },
    robin: { name: 'take turns: one from each part', run: xss => { const out = []; for (let i = 0; i < Math.max(0, ...xss.map(x => x.length)); i++) for (const xs of xss) if (i < xs.length) out.push(xs[i]); return out; } },
  };
  const RETS = { one: { name: '[a]', run: a => [a] }, two: { name: '[a, a]', run: a => [a, a] }, none: { name: '[]', run: () => [] } };
  const eq = (a, b) => JSON.stringify(a) === JSON.stringify(b);
  const paths = (join, ret, law, x) => {
    const J = JOINS[join].run, R = RETS[ret].run;
    if (law === 'square') { const a = J(x), b = x.map(J); return { a, b, endA: J(a), endB: J(b) }; }
    const a = law === 'left' ? R(x) : x.map(R);
    return { a, b: null, endA: J(a), endB: x };
  };
  // All lists of length at most `max` over the given choices; numbers are filled in afterwards.
  const listsOf = (choices, max) => {
    let layer = [[]], all = [[]];
    for (let n = 0; n < max; n++) { layer = layer.flatMap(l => choices.map(c => [...l, c])); all = all.concat(layer); }
    return all;
  };
  const number = shape => { let n = 0; const go = s => (Array.isArray(s) ? s.map(go) : ++n); return go(shape); };
  const POOL = { flat: listsOf(['x'], 3).map(number), deep: listsOf(listsOf(listsOf(['x'], 2), 2), 2).map(number) };
  const LAWS = ['square', 'left', 'right'];
  const check = (join, ret, law) => (law === 'square' ? POOL.deep : POOL.flat).find(x => { const p = paths(join, ret, law, x); return !eq(p.endA, p.endB); }) ?? null;
  return { MONADS, anatomy, STEPS, thread, programs, JOINS, RETS, paths, check, LAWS, POOL, eq };
})();

(() => {
  const { verdict, button, mount, register } = window.CatsUI, L = window.CatsLogic10_1;
  const esc = s => String(s).replace(/[&<>]/g, c => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;' }[c]));
  const select = (key, options, value) => `<select data-pick="${key}" style="max-width:100%">${options.map(([v, t]) => `<option value="${esc(v)}"${String(v) === String(value) ? ' selected' : ''}>${esc(t)}</option>`).join('')}</select>`;
  const C = t => `<code>${esc(t)}</code>`;
  const pre = t => `<pre tabindex="0"><code>${esc(t)}</code></pre>`;

  register('x10_1-anatomy', root => {
    let m = 'Option', f = 'half', g = 'pred', x = 8, stage = 0;
    const draw = mount(root, () => {
      const M = L.MONADS[m], r = L.anatomy(m, f, g, x), names = Object.entries(M.funs).map(([n, q]) => [n, `${n} n = ${q.code}`]);
      const rows = [
        ['a', `a : Nat`, String(x), 'The input. Nothing has run yet.'],
        ['f a', `M Nat`, r.text.fa, `<b>Run f.</b> ${r.story[0]}`],
        ['map g (f a)', `M (M Nat)`, r.text.mapped, `<b>Map g over it.</b> ${r.story[1]} The type now has one M too many.`],
        ['join (map g (f a))', `M Nat`, r.text.out, `<b>Join.</b> ${r.story[2]}`],
      ];
      const note = stage === 3 ? (f === 'ret' && g === 'ret' ? ' Both functions were <code>ret</code>, so nothing happened at all.' : f === 'ret' ? ` Here f was <code>ret</code>, so the result is the same as <code>g a</code>. That is one of the identity laws.` : g === 'ret' ? ` Here g was <code>ret</code>, so the result is the same as <code>f a</code>. That is the other identity law.` : '') : '';
      return `<h4>Inside the fish: f &gt;=&gt; g, in three moves</h4><p>The moves are the same for every monad. What <code>map</code> and <code>join</code> do is different. Predict the last line before you get there.</p>
<div class="bar">${Object.keys(L.MONADS).map(n => button(n, n === m, `data-act="m:${n}"`)).join('')}</div>
<div class="bar"><label style="max-width:100%">first f: ${select('f', names, f)}</label></div><div class="bar"><label style="max-width:100%">then g: ${select('g', names, g)}</label></div>
<div class="bar"><label>input a = ${select('x', M.inputs.map(v => [v, v]), x)}</label><span>Here M is ${C(m === 'Except' ? 'Except String' : m)}.</span></div>
<div class="table"><table><tr><th>Expression</th><th>Type</th><th>Value</th></tr>${rows.map(([e, t, v], i) => `<tr${i > stage ? ' style="opacity:.35"' : ''}><td class="${i === stage ? 'hot' : ''}">${C(e)}</td><td class="${i === stage ? 'hot' : ''}">${C(t.replace('a : ', ''))}</td><td class="${i === stage ? 'hot' : ''}">${i > stage ? '…' : C(v)}</td></tr>`).join('')}</table></div>
<p aria-live="polite" style="min-height:5.5em">${rows[stage][3]}${note}</p>
<div class="bar"><button data-act="back" aria-disabled="${stage === 0}"${stage === 0 ? ' style="opacity:.5"' : ''}>Back</button>${button(stage < 3 ? 'Next move' : 'Start again', null, 'data-act="next"')}<span>Move ${stage} of 3</span></div>`;
    }, d => {
      if (d.act.startsWith('m:')) {
        m = d.act.slice(2); const M = L.MONADS[m], n = Object.keys(M.funs);
        if (!M.funs[f]) f = n[0]; if (!M.funs[g]) g = n[1]; if (!M.inputs.includes(x)) x = M.inputs[2]; stage = 0; return;
      }
      if (d.act === 'back') { if (!stage) return false; stage--; } else stage = stage < 3 ? stage + 1 : 0;
    });
    root.addEventListener('change', e => {
      const k = e.target.dataset.pick, v = e.target.value;
      if (k === 'f') f = v; else if (k === 'g') g = v; else x = Number(v);
      stage = 0; draw();
    });
  });

  register('x10_1-state', root => {
    let steps = ['ticket', 'ticket', 'ticket'], s0 = 0, wiring = 'new', view = 'do';
    const views = { do: 'do-notation', bind: 'Unfolded to bind', hand: 'Threaded by hand', global: 'Global variable' };
    const presets = { 'Three tickets': ['ticket', 'ticket', 'ticket'], 'Set in between': ['ticket', 'set', 'ticket'], 'Only looking': ['get', 'ret', 'get'] };
    const draw = mount(root, () => {
      const t = L.thread(steps, s0, wiring), good = L.thread(steps, s0, 'new'), code = L.programs(steps, s0, wiring)[view];
      const same = t.result === good.result && t.final === good.final;
      const X = i => 20 + i * 150, label = (x, y, s, style = '') => `<text x="${x}" y="${y}" text-anchor="middle" style="font:14px var(--sans);fill:var(--ink);${style}">${s}</text>`;
      const wire = (x1, x2, s, bad) => `<g class="map ${bad ? 'bad' : 'b'}"><path d="M${x1},92 L${x2},92" marker-end="url(#mh101)"/></g>${label((x1 + x2) / 2 - 2, 84, s, `fill:var(--${bad ? 'bad' : 'cat'});font-weight:600`)}`;
      const svg = `<svg viewBox="0 0 530 150" role="img" aria-label="The state runs through the three steps from left to right; each step also gives a value"><defs><marker id="mh101" viewBox="0 0 10 10" refX="8" refY="5" markerWidth="8" markerHeight="8" markerUnits="userSpaceOnUse" orient="auto"><path d="M1,1 L9,5 L1,9" fill="none" stroke="context-stroke" stroke-width="1.5"/></marker></defs>
${t.rows.map((r, i) => `${wire(X(i), X(i) + 48, r.given, wiring === 'old' && i > 0)}<rect x="${X(i) + 52}" y="70" width="92" height="44" rx="8" style="fill:var(--cat-bg);stroke:var(--cat)"/>${label(X(i) + 98, 97, L.STEPS[r.step].code, 'font:13px var(--mono)')}${r.value === null ? label(X(i) + 98, 26, '()', 'fill:var(--soft)') : label(X(i) + 98, 26, `${'xyz'[i]} = ${r.value}`, 'fill:var(--set);font-weight:600')}<g class="map a"><path d="M${X(i) + 98},68 L${X(i) + 98},36" marker-end="url(#mh101)"/></g>${wiring === 'old' && i < 2 ? label(X(i) + 98, 138, `${r.after} is lost`, 'fill:var(--bad);font-size:12.5px') : ''}`).join('')}${wire(X(3) - 2, X(3) + 46, t.final, false)}</svg>`;
      const text = wiring === 'new'
        ? `Every step receives the state that the step before it left behind. The result is <b>(${t.result}, ${t.final})</b>: value ${t.result}, final state ${t.final}. ${new Set(t.rows.flatMap(r => [r.given, r.after])).size === 1 ? 'No step here changes the state, so the same number runs through the whole wire.' : ''}`
        : same ? `Every step receives the <b>first</b> state, which is wrong. But the result is still (${t.result}, ${t.final}). ${steps.slice(0, 2).every(k => L.STEPS[k].run(s0)[1] === s0) ? 'With this start, the first two steps leave the state as it was, so nobody notices the mistake.' : 'The steps after a change do not look at the state, so nobody notices the mistake.'} Such a bug waits for the next change to the program.`
          : `Every step receives the <b>first</b> state. The result is (${t.result}, ${t.final}) instead of (${good.result}, ${good.final}). All types are right, so no compiler complains.`;
      const remark = { do: 'The state is not mentioned at all.', bind: 'The state is still not mentioned. It is hidden in the definition of <code>bind</code>.', hand: 'Here you see every state, and you must number them correctly.', global: 'The impure original, in Python. The state is a variable that anybody can change.' }[view];
      return `<h4>Where does the state go?</h4><p>Build a program of three steps. Its value is the sum of the values it collected.</p>
<div class="bar">${Object.entries(presets).map(([n, p]) => button(n, p.join() === steps.join(), `data-act="load:${n}"`)).join('')}</div>
<div class="bar">${steps.map((k, i) => `<label>${i + 1}. ${select('step' + i, Object.entries(L.STEPS).map(([n, q]) => [n, q.code]), k)}</label>`).join('')}<label>start state ${select('s0', [0, 5, 10].map(v => [v, v]), s0)}</label></div>
<div class="bar">${button('Correct wiring', wiring === 'new', 'data-act="wire:new"')}${button('Mistake: reuse the first state', wiring === 'old', 'data-act="wire:old"')}</div>
${svg}<p aria-live="polite" style="min-height:4.5em">${text}</p>
<div class="bar" role="group" aria-label="Show the program as">${Object.entries(views).map(([k, n]) => button(n, k === view, `data-act="view:${k}"`)).join('')}</div>
${pre(code)}<p>${remark}${wiring === 'old' && (view === 'do' || view === 'bind') ? ' <b>This program cannot make the mistake above</b>: <code>bind</code> passes the state on, and it does so correctly every time. Look at “Threaded by hand” to see how the mistake is written.' : ''}${wiring === 'old' && view === 'global' ? ' It does not make the mistake either, because there is only one variable.' : ''}</p>`;
    }, d => {
      const [k, v] = d.act.split(':');
      if (k === 'load') steps = [...presets[v]]; else if (k === 'wire') wiring = v; else view = v;
    });
    root.addEventListener('change', e => {
      const k = e.target.dataset.pick;
      if (k === 's0') s0 = Number(e.target.value); else steps[+k.slice(4)] = e.target.value;
      draw();
    });
  });

  register('x10_1-laws', root => {
    let join = 'concat', ret = 'one', law = 'square', at = { square: [[[1, 2], [3]], [[], [4, 5]]], left: [1, 2, 3], right: [1, 2, 3] }, k = 0;
    const text = v => (Array.isArray(v) ? `[${v.map(text).join(', ')}]` : String(v));
    const box = (v, depth = 0) => (Array.isArray(v) ? `<span style="display:inline-flex;flex-wrap:wrap;gap:.25rem;align-items:center;min-width:1.4rem;min-height:1.5rem;padding:.22rem .3rem;border:2px solid var(--${['cat', 'set', 'good'][depth]});border-radius:6px">${v.map(q => box(q, depth + 1)).join('')}</span>` : `<span style="padding:0 .15rem">${v}</span>`);
    const cell = (v, note) => `<div style="margin:.3rem 0">${box(v)}<br>${C(text(v))}${note ? ` <span style="color:var(--soft)">${note}</span>` : ''}</div>`;
    const down = t => `<div style="color:var(--soft)">↓ ${t}</div>`;
    const laws = { square: 'Square (associativity)', left: 'Left triangle', right: 'Right triangle' };
    const draw = mount(root, () => {
      const x = at[law], p = L.paths(join, ret, law, x), ok = L.eq(p.endA, p.endB), J = '<code>join</code>', R = '<code>ret</code>';
      const bad = Object.fromEntries(L.LAWS.map(l => [l, L.check(join, ret, l)])), all = L.LAWS.every(l => bad[l] === null);
      const board = law === 'square'
        ? `${cell(x, 'three layers')}<div class="cols" style="grid-template-columns:1fr 1fr"><div>${down(`${J} on the outside: μT`)}${cell(p.a)}${down(`${J}: μ`)}${cell(p.endA)}</div><div>${down(`${J} inside each part: Tμ`)}${cell(p.b)}${down(`${J}: μ`)}${cell(p.endB)}</div></div>`
        : `${cell(x, 'one layer')}${down(law === 'left' ? `${R} around the whole list: ηT` : `${R} around each element: Tη`)}${cell(p.a)}${down(`${J}: μ`)}${cell(p.endA)}`;
      const lines = L.LAWS.map(l => `<li>${verdict(bad[l] === null, `${laws[l]}: ${bad[l] === null ? `no counterexample among ${(l === 'square' ? L.POOL.deep : L.POOL.flat).length} small lists.` : `fails, for example at ${C(text(bad[l]))}.`}`)}${bad[l] === null ? '' : ` ${button('Show', null, `data-act="show:${l}" aria-label="Show the counterexample for: ${laws[l]}"`)}`}</li>`).join('');
      const why = all ? (join === 'strict' ? 'All three hold. So <b>List carries a second monad</b>, with the same functor and the same <code>ret</code>. The text says more about it.' : 'All three hold. This is the list monad.')
        : ret !== 'one' ? 'This <code>ret</code> does not mean “nothing added”: one value should become a list with exactly this one value.'
          : join === 'first' ? 'This join throws parts away. The square and the left triangle survive, but the right triangle wants every element back.'
            : join === 'robin' ? 'Both triangles hold, and only the square fails. So associativity does not follow from the other two laws.'
              : 'Each part keeps its own order, but the parts swap places. In the right triangle every part has one element, so the whole list comes out backwards. In the square, the two ways turn different layers around.';
      return `<h4>Is it a monad? Test the three laws on lists</h4><p>Choose what <code>join</code> and <code>ret</code> should do. Then compare the two ways through the diagram.</p>
<div class="bar"><label style="max-width:100%">join: ${select('join', Object.entries(L.JOINS).map(([n, q]) => [n, q.name]), join)}</label></div><div class="bar"><label>ret a = ${select('ret', Object.entries(L.RETS).map(([n, q]) => [n, q.name]), ret)}</label></div>
<div class="bar">${L.LAWS.map(l => button(laws[l], l === law, `data-act="law:${l}"`)).join('')}${button('Another list', null, 'data-act="other"')}</div>
${board}<p aria-live="polite">${verdict(ok, ok ? (law === 'square' ? 'Both ways give the same list.' : 'We are back at the list we started from.') : law === 'square' ? 'The two ways give different lists.' : `We should be back at ${C(text(x))}, and we are not.`)}</p>
<p>That was one list. Checking many:</p><ul class="checks">${lines}</ul><p>${why}</p>`;
    }, d => {
      const [a, v] = d.act.split(':');
      if (a === 'law') law = v;
      else if (a === 'show') { law = v; at[v] = L.check(join, ret, v); }
      else { const pool = law === 'square' ? L.POOL.deep : L.POOL.flat; k += 37; at[law] = law === 'square' ? pool[60 + (k % (pool.length - 60))] : pool[k % pool.length]; }
    });
    root.addEventListener('change', e => { if (e.target.dataset.pick === 'join') join = e.target.value; else ret = e.target.value; draw(); });
  });
})();
