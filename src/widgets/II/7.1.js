// Lecture II 7.1. CatsLogicII7_1 is pure and tested in test/II/7.1.test.mjs; the rest draws it.
window.CatsLogicII7_1 = (() => {
  const num = v => String(Math.round(v * 100) / 100).replace('-', '−');

  /* ---------- Anatomy of the co-fish: one recipe, three comonads ---------- */

  // Each comonad: its values, how to duplicate, map, and how the focus and the places are called.
  const SHOPS = { 'VAT 20 %, free from 50 €': { vat: 20, free: 50 }, 'VAT 0 %, free from 50 €': { vat: 0, free: 50 }, 'VAT 20 %, free from 60 €': { vat: 20, free: 60 } };
  const MEASURED = [3, 5, 10, 6, 2, 4, 9];
  const STREAMS = {
    measured: { name: 'measurements', at: n => MEASURED[n] ?? 0, note: 'seven measurements, then 0 for ever' },
    squares: { name: 'squares', at: n => n * n, note: 'n² at place n' },
    spike: { name: 'one spike', at: n => (n === 5 ? 12 : 0), note: '12 at place 5, and 0 everywhere else' },
    zigzag: { name: 'zigzag', at: n => (n % 2 ? 6 : 0), note: '0, 6, 0, 6, …' },
  };
  const RINGS = { 'one 9': [9, 0, 0, 0, 0], 'rising': [1, 2, 3, 4, 5], 'all 4': [4, 4, 4, 4, 4] };
  const COMONADS = {
    Environment: {
      inputs: Object.keys(SHOPS), place: 'the only place',
      funs: {
        gross: { code: 'price + VAT', run: w => w.v + w.v * w.e.vat / 100 },
        withPostage: { code: 'price + 5, unless it is large enough to be sent for free', run: w => (w.v < w.e.free ? w.v + 5 : w.v) },
        extract: { code: 'the price, whatever the shop', run: w => w.v },
      },
      value: k => ({ v: 40, e: SHOPS[k] }), views: w => [w],
    },
    Stream: {
      inputs: ['measured', 'squares', 'zigzag'], place: 'the head',
      funs: {
        sum2: { code: 's 0 + s 1', run: s => s(0) + s(1) },
        change: { code: 's 1 − s 0', run: s => s(1) - s(0) },
        max3: { code: 'the largest of s 0, s 1, s 2', run: s => Math.max(s(0), s(1), s(2)) },
        extract: { code: 's 0', run: s => s(0) },
      },
      value: k => STREAMS[k].at, views: s => [0, 1, 2, 3].map(n => k => s(n + k)),
    },
    Ring: {
      inputs: Object.keys(RINGS), place: 'cell 0',
      funs: {
        neighbours: { code: 'left neighbour + right neighbour', run: r => r[r.length - 1] + r[1] },
        highest: { code: 'the largest of the cell and its two neighbours', run: r => Math.max(r[r.length - 1], r[0], r[1]) },
        extract: { code: 'the cell itself', run: r => r[0] },
      },
      value: k => RINGS[k], views: r => r.map((_, n) => r.map((__, k) => r[(n + k) % r.length])),
    },
  };
  // The values that f leaves in every place, and the comonadic value they form.
  const refill = (kind, w, f) => {
    const C = COMONADS[kind], run = C.funs[f].run;
    if (kind === 'Environment') return { v: run(w), e: w.e };
    if (kind === 'Stream') return n => run(k => w(n + k));
    return C.views(w).map(run);
  };
  const cofish = (kind, w, f, g) => COMONADS[kind].funs[g].run(refill(kind, w, f));

  /* ---------- Filters on a stream ---------- */

  const FILTERS = {
    avg2: { name: 'average of 2', width: 2, run: s => (s(0) + s(1)) / 2, twice: '(s 0 + 2 · s 1 + s 2) / 4, a weighted average of three entries' },
    avg3: { name: 'average of 3', width: 3, run: s => (s(0) + s(1) + s(2)) / 3, twice: '(s 0 + 2 · s 1 + 3 · s 2 + 2 · s 3 + s 4) / 9, a weighted average of five entries' },
    change: { name: 'change', width: 2, run: s => s(1) - s(0), twice: 's 2 − 2 · s 1 + s 0, the change of the change' },
    max3: { name: 'largest of 3', width: 3, run: s => Math.max(s(0), s(1), s(2)), twice: 'the largest of s 0, …, s 4' },
    next: { name: 'the next entry', width: 2, uses: [1], run: s => s(1), twice: 's 2, the next but one' },
    tenfold: { name: '10 · s 0', width: 1, run: s => 10 * s(0), twice: '100 · s 0' },
  };
  const extend = (f, s) => n => FILTERS[f].run(k => s(n + k));

  /* ---------- Cells on a ring ---------- */

  const RULES = {
    90: { name: 'exactly one neighbour is on', short: 'exactly one of the two neighbours is on' },
    232: { name: 'majority of three', short: 'at least two of the three cells are on' },
    30: { name: 'left differs from “own or right”', short: 'the left cell differs from “own or right”' },
    170: { name: 'copy the right neighbour', short: 'the right neighbour is on' },
    204: { name: 'keep your own state (extract)', short: 'the cell itself is on' },
  };
  const at = (w, i) => w[((i % w.length) + w.length) % w.length];
  const answer = (rule, l, c, r) => (rule >> (4 * l + 2 * c + r)) & 1;
  const viewFrom = (w, x) => w.map((_, k) => at(w, x + k));
  const askFocus = (rule, v) => answer(rule, at(v, -1), v[0], v[1]);
  const stepRing = (rule, w) => w.map((_, x) => askFocus(rule, viewFrom(w, x)));

  /* ---------- Candidates for duplicate on three places ---------- */

  // duplicate w at x, at y is w (op x y).
  const DUPS = {
    turn: { name: 'turn: view x starts at x and goes round', op: (x, y) => (x + y) % 3 },
    clamp: { name: 'stop at the end: view x starts at x, and the last value repeats', op: (x, y) => Math.min(x + y, 2) },
    copy: { name: 'copy: the original everywhere', op: (x, y) => y },
    stuck: { name: 'stuck: every view shows one value only', op: x => x },
    nosy: { name: 'nosy: from elsewhere, you see yourself and otherwise only the old focus', op: (x, y) => (x === 0 ? y : y === 0 ? x : 0) },
    back: { name: 'wrong sign: view x starts x places earlier', op: (x, y) => (y - x + 3) % 3 },
  };
  const P = [0, 1, 2], W3 = ['a', 'b', 'c'];
  const dup = (d, w) => P.map(x => P.map(y => w[DUPS[d].op(x, y)]));
  const laws = d => {
    const v = dup(d, W3), one = v[0], two = v.map(r => r[0]);
    const outer = dup(d, v), inner = v.map(r => dup(d, r)); // both are three layers deep
    const bad = P.flatMap(x => P.flatMap(y => P.filter(z => outer[x][y][z] !== inner[x][y][z]).map(z => [x, y, z])));
    return { views: v, one, two, outer, inner, bad, ok: [one.join() === W3.join(), two.join() === W3.join(), !bad.length] };
  };

  return { num, SHOPS, STREAMS, RINGS, COMONADS, refill, cofish, FILTERS, extend, RULES, answer, viewFrom, askFocus, stepRing, DUPS, W3, dup, laws };
})();

(() => {
  if (!window.CatsUI) return;
  const L = window.CatsLogicII7_1, { verdict, button, mount, register } = window.CatsUI, num = L.num;
  const cell = (t, style = '') => `<span style="display:inline-block;min-width:1.7rem;padding:.1rem .3rem;margin:.1rem;text-align:center;border:1px solid var(--line);border-radius:5px;${style}">${t}</span>`;
  const FOCUS = 'border:2px solid var(--set);font-weight:600;', NEW = 'border:2px solid var(--cat);font-weight:600;';

  register('x7_1-anatomy', root => {
    let kind = 'Stream', input = 'measured', f = 'sum2', g = 'change';
    const load = k => { kind = k; const C = L.COMONADS[k], n = Object.keys(C.funs); input = C.inputs[0]; [f, g] = n; };
    const label = k => (kind === 'Stream' ? L.STREAMS[k].name : k);
    const show = w => (kind === 'Environment' ? `${cell(`${num(w.v)} €`, FOCUS)} in the shop “VAT ${w.e.vat} %, free from ${w.e.free} €”`
      : kind === 'Stream' ? [0, 1, 2, 3, 4].map(n => cell(num(w(n)), n ? '' : FOCUS)).join('') + '…'
        : w.map((v, n) => cell(num(v), n ? '' : FOCUS)).join('') + ' and round');
    mount(root, () => {
      const C = L.COMONADS[kind], w = C.value(input), views = C.views(w), filled = L.refill(kind, w, f), end = L.cofish(kind, w, f, g);
      const pick = (which, now) => Object.entries(C.funs).map(([n]) => button(n, n === now, `data-act="${which}:${n}"`)).join('');
      const what = kind === 'Environment' ? 'There is one value, so there is one place and one view: the whole of w. The environment is kept beside it.'
        : kind === 'Stream' ? 'Place n gets the stream as it looks from place n. (The first four are shown.)' : 'Every cell gets the whole ring, turned so that this cell is the first.';
      const same = f === 'extract' ? ' Since f only extracts, every place gets back the value that it had. This is the law “extract =>= g is g”.' : '';
      const last = g === 'extract' ? ' Since g only extracts, the answer is what f gives for the whole of w. This is the law “f =>= extract is f”.' : '';
      return `<h4>The co-fish in three moves</h4>
<p>Two functions f : W A → B and g : W B → C are composed. The orange frame marks the focus.</p>
<div class="bar"><b>W</b> ${Object.keys(L.COMONADS).map(k => button(k, k === kind, `data-act="kind:${k}"`)).join('')}</div>
<div class="bar"><b>w</b> ${C.inputs.map(k => button(label(k), k === input, `data-act="in:${k}"`)).join('')}</div>
<div class="bar"><b>f</b> ${pick('f', f)}</div><div class="bar"><b>g</b> ${pick('g', g)}</div>
<p>f = ${f}: ${C.funs[f].code}.<br>g = ${g}: ${C.funs[g].code}.</p>
<ol>
<li><b>w</b>, a W A:<br>${show(w)}</li>
<li><b>duplicate w</b>, a W (W A). ${what}<br>${views.map((v, n) => `<div style="margin:.2rem 0">${kind === 'Environment' ? '' : `place ${n}: `}${show(v)}</div>`).join('')}</li>
<li><b>map f (duplicate w)</b>, a W B. The function f has looked at every view, and its answer has taken the place of the view.${same}<br>${show(filled)}</li>
<li><b>g (map f (duplicate w))</b>, a C. The function g looks at the new values, from the old focus.${last}<br>${cell(num(end), NEW)}</li>
</ol>
<p aria-live="polite">So (${f} =>= ${g}) w = <b>${num(end)}</b>. A monad goes the other way about: first f, then map g, and only then the special function, join. Here the special function, duplicate, comes first.</p>`;
    }, d => {
      const [k, v] = (d.act ?? '').split(/:(.*)/);
      if (k === 'kind') load(v); else if (k === 'in') input = v; else if (k === 'f') f = v; else if (k === 'g') g = v; else return false;
    });
  });

  register('x7_1-filter', root => {
    let src = 'measured', f = 'avg3', x = 1, passes = 1;
    const N = 9;
    mount(root, () => {
      const F = L.FILTERS[f], s = L.STREAMS[src].at, rows = [s, L.extend(f, s)];
      if (passes === 2) rows.push(L.extend(f, rows[1]));
      const uses = F.uses ?? Array.from({ length: F.width }, (_, k) => k), last = rows.length - 1;
      // Which places does the chosen entry of the last row depend on, row by row?
      const used = [...rows].map(() => new Set()); used[last].add(x);
      for (let r = last; r > 0; r--) for (const n of used[r]) for (const k of uses) used[r - 1].add(n + k);
      const names = ['s', 'extend f s', 'extend f (extend f s)'];
      const head = `<tr><th scope="row">place</th>${Array.from({ length: N }, (_, n) => `<th scope="col" style="text-align:center">${n}</th>`).join('')}<td></td></tr>`;
      const body = rows.map((r, i) => `<tr><th scope="row"><code>${names[i]}</code></th>${Array.from({ length: N }, (_, n) => {
        const on = used[i].has(n), st = on ? `border:2px solid var(--${i === last ? 'cat' : 'set'});border-radius:5px;font-weight:600;` : '';
        return `<td style="text-align:center">${i === last ? button(num(r(n)), n === x, `data-act="x:${n}" aria-label="place ${n}, value ${num(r(n))}" style="padding:.15rem .3rem;min-width:2rem;${st}"`) : `<span style="display:inline-block;min-width:2rem;padding:.15rem .2rem;${st}">${num(r(n))}</span>`}</td>`;
      }).join('')}<td>…</td></tr>`).join('');
      const seen = [0, 1, 2, 3, 4].map(k => cell(num(s(x + k)), used[0].has(x + k) ? FOCUS : '')).join('') + '…';
      const out = [...used[0]].some(n => n >= N) ? ' Some of the entries that it needs are further right than the table shows.' : '';
      const note = f === 'tenfold' ? 'This f looks only at its own place. So <code>map</code> could do the job, and extend is not needed.'
        : f === 'next' ? `Every entry moves one place to the left. So <code>extend f</code> is the function <code>tail</code>${passes === 2 ? ', here used twice' : ''}.`
          : src === 'spike' && passes === 1 ? `One spike in s, and ${F.width === 1 ? 'one entry' : `${F.width} entries`} of the result know about it. They lie to the left of the spike or at it, because an entry can see what comes after it and not what came before.`
            : src === 'zigzag' && f === 'avg2' ? 'The average of a 0 and a 6 is 3 wherever you stand, so the zigzag is smoothed away completely.'
              : src === 'squares' && f === 'change' ? (passes === 1 ? 'The changes between squares are the odd numbers.' : 'The changes of the odd numbers are always 2.')
                : 'Each entry of the result was computed by the same f, from a different view.';
      return `<h4>A filter runs over a stream</h4>
<p>Choose a stream and a function f. Then choose a place in the last row to see where its value comes from.</p>
<div class="bar"><b>s</b> ${Object.entries(L.STREAMS).map(([k, r]) => button(r.name, k === src, `data-act="src:${k}"`)).join('')}</div>
<div class="bar"><b>f s</b> ${Object.entries(L.FILTERS).map(([k, r]) => button(r.name, k === f, `data-act="f:${k}"`)).join('')}</div>
<div class="bar"><b>passes</b> ${button('one', passes === 1, 'data-act="p:1"')}${button('two', passes === 2, 'data-act="p:2"')}</div>
<p>s: ${L.STREAMS[src].note}.</p>
<div class="table"><table>${head}${body}</table></div>
<p aria-live="polite">The view from place ${x}: ${seen}<br>${passes === 1 ? `f looks at this view and answers <b>${num(rows[1](x))}</b>. That goes into place ${x}.` : `Two passes give <b>${num(rows[2](x))}</b>. One pass with <code>f =>= f</code> gives the same: ${F.twice}.`}${out}</p>
<p>${note}</p>`;
    }, d => {
      const [k, v] = (d.act ?? '').split(':');
      if (k === 'src') src = v; else if (k === 'f') f = v; else if (k === 'p') passes = +v; else if (k === 'x') x = +v; else return false;
    });
  });

  register('x7_1-automaton', root => {
    const N = 12, one = () => Array.from({ length: N }, (_, i) => +(i === 5));
    let rule = 90, past = [], w = one(), x = 4;
    const STARTS = { 'one cell on': one, 'three in a row': () => Array.from({ length: N }, (_, i) => +(i > 3 && i < 7)), 'every other cell': () => Array.from({ length: N }, (_, i) => i % 2), 'all on': () => Array(N).fill(1) };
    const box = (v, st = '') => `<span style="flex:1 1 0;max-width:2.4rem;height:1.5rem;border:1px solid var(--line);border-radius:3px;background:var(--${v ? 'cat' : 'bg'});${st}"></span>`;
    const row = r => `<div style="display:flex;gap:2px;margin:2px 0" aria-hidden="true">${r.map(v => box(v)).join('')}</div>`;
    mount(root, () => {
      const next = L.stepRing(rule, w), v = L.viewFrom(w, x), l = v[N - 1], c = v[0], r = v[1], on = q => (q ? 'on' : 'off');
      const same = next.join() === w.join();
      const cells = w.map((q, i) => { const nb = i === (x + N - 1) % N || i === (x + 1) % N;
        return `<button data-act="x:${i}" aria-pressed="${i === x}" aria-label="cell ${i}, ${on(q)}" style="flex:1 1 0;max-width:2.4rem;min-width:0;height:2rem;padding:0;border-radius:3px;background:var(--${q ? 'cat' : 'bg'});border:${i === x ? '3px solid var(--set)' : nb ? '3px dashed var(--set)' : '1px solid var(--soft)'}"></button>`; }).join('');
      const table = [7, 6, 5, 4, 3, 2, 1, 0].map(k => { const [a, b, d] = [k >> 2 & 1, k >> 1 & 1, k & 1], hit = a === l && b === c && d === r;
        return `<td style="text-align:center;${hit ? 'outline:2px solid var(--set);font-weight:600' : ''}">${[a, b, d].map(q => (q ? '■' : '□')).join('')}<br>${L.answer(rule, a, b, d) ? '■' : '□'}</td>`; }).join('');
      return `<h4>Cells on a ring</h4>
<p>Twelve cells, on (filled) or off. The last one is a neighbour of the first. Choose a cell as the focus: its left and right neighbours get a dashed frame.</p>
<div class="bar"><b>Rule</b> ${Object.entries(L.RULES).map(([k, q]) => button(q.name, +k === rule, `data-act="rule:${k}"`)).join('')}</div>
<div class="bar"><b>Start</b> ${Object.keys(STARTS).map(k => button(k, null, `data-act="start:${k}"`)).join('')}</div>
${past.length ? `<p>Earlier generations:</p>${past.slice(-6).map(row).join('')}` : ''}
<p>Now:</p><div style="display:flex;gap:2px">${cells}</div>
<p>Next, one answer from each place:</p><div style="display:flex;gap:2px" aria-hidden="true">${next.map((q, i) => box(q, i === x ? 'border:3px solid var(--set)' : '')).join('')}</div>
<div class="bar">${button('Next generation', null, 'data-act="step"')}${button(`Switch cell ${x} ${on(!c)}`, null, 'data-act="flip"')}</div>
<p>The view from cell ${x}, with this cell first: ${v.map(q => (q ? '■' : '□')).join(' ')}</p>
<p>The rule as a table. Above: left, own, right. Below: the answer.</p><div class="table"><table><tr>${table}</tr></table></div>
<p aria-live="polite">Generation ${past.length}. From cell ${x}, the left neighbour is ${on(l)}, the cell itself ${on(c)}, the right neighbour ${on(r)}. Is it true that ${L.RULES[rule].short}? ${next[x] ? 'Yes, so cell' : 'No, so cell'} ${x} will be <b>${on(next[x])}</b>. ${same ? 'No cell changes in this step, so from now on all generations are equal.' : `${next.filter((q, i) => q !== w[i]).length} of the ${N} cells will change.`}${rule === 204 ? ' This rule is extract. Extending it changes nothing, and that is a law.' : rule === 170 ? ' All cells move one place to the left.' : ''}</p>`;
    }, d => {
      const [k, v] = (d.act ?? '').split(':');
      if (k === 'rule') rule = +v; else if (k === 'x') x = +v;
      else if (k === 'start') { w = STARTS[v](); past = []; }
      else if (k === 'step') { past.push(w); w = L.stepRing(rule, w); }
      else if (k === 'flip') { w = w.map((q, i) => (i === x ? 1 - q : q)); past = []; }
      else return false;
    });
  });

  register('x7_1-laws', root => {
    let d = 'turn', x = 1;
    const WHY = {
      turn: 'All three hold. This is the comonad of a ring with three places. The table reads a b c, b c a, c a b.',
      clamp: 'All three hold. So <b>the same functor carries a second comonad</b>: three places in a row, where you can only go forwards and stop at the last one.',
      copy: 'Nobody moves: every place gets the view from the old focus. The first law cannot see this, because at the focus the view is right. The second law can: extracting from every view gives a everywhere.',
      stuck: 'Every place knows its own value and sees nothing else. Now the second law is satisfied, and the first one fails: the view from the focus should be the original.',
      nosy: 'The first two laws hold, and still something is wrong. From places 1 and 2 you see only yourself and the old focus. If you go to place 1 and from there on, you get lost. Only the third law asks about two moves in a row.',
      back: 'The view from the focus is right, but place 1 got the view that belongs to place 2, and the other way round. So the focus of view 1 is c, not b.',
    };
    const line = r => r.map((v, i) => cell(v, i ? '' : FOCUS)).join('');
    mount(root, () => {
      const q = L.laws(d), diff = (z, y, k) => q.outer[x][y][k] !== q.inner[x][y][k];
      const grid = g => g.map((r, y) => `<div style="white-space:nowrap">${r.map((v, k) => cell(v, diff(0, y, k) ? 'border:2px solid var(--bad);color:var(--bad);font-weight:600;' : '')).join('')}</div>`).join('');
      return `<h4>Is it a duplicate? Test the laws on three places</h4>
<p>The value is w = ${line(L.W3)}, with places 0, 1, 2. <code>extract</code> takes the value at place 0. Choose what duplicate should do.</p>
<div class="bar">${Object.entries(L.DUPS).map(([k, v]) => button(v.name.split(':')[0], k === d, `data-act="d:${k}"`)).join('')}</div>
<p>${L.DUPS[d].name.replace(/^./, c => c.toUpperCase())}.</p>
<p><b>duplicate w</b>, one view for each place:</p>${q.views.map((r, n) => `<div>place ${n}: ${line(r)}</div>`).join('')}
<ul class="checks" aria-live="polite">
<li>${verdict(q.ok[0], `<code>extract (duplicate w) = w</code>. The view from the focus is ${q.one.join(' ')}.`)}</li>
<li>${verdict(q.ok[1], `<code>map extract (duplicate w) = w</code>. The first value of each view: ${q.two.join(' ')}.`)}</li>
<li>${verdict(q.ok[2], `<code>duplicate (duplicate w) = map duplicate (duplicate w)</code>. ${q.ok[2] ? 'All 27 values agree.' : `${q.bad.length} of the 27 values differ${q.bad.some(b => b[0] === x) ? '' : `, none of them at place ${x}`}.`}`)}</li></ul>
<div class="bar"><b>Third law at place</b> ${[0, 1, 2].map(n => button(n, n === x, `data-act="x:${n}"`)).join('')}</div>
<div class="cols" style="grid-template-columns:1fr 1fr"><div><code>duplicate (duplicate w)</code>${grid(q.outer[x])}</div><div><code>map duplicate (duplicate w)</code>${grid(q.inner[x])}</div></div>
<p>${WHY[d]}</p>`;
    }, e => {
      const [k, v] = (e.act ?? '').split(':');
      if (k === 'd') d = v; else if (k === 'x') x = +v; else return false;
    });
  });
})();
