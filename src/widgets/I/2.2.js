// Lecture 2.2: monomorphisms and the simplest types. Pure logic first (tested in test/2.2.test.mjs).
window.CatsLogic2_2 = (() => {
  const L = window.CatsLogic;
  // f : A -> B. All pairs h1 != h2 : C -> A, and how many of them f fails to tell apart.
  const monoCount = (f, nC) => {
    const hs = [...L.functions(nC, f.length)];
    let distinct = 0, fooled = 0;
    for (let i = 0; i < hs.length; i++) for (let j = i + 1; j < hs.length; j++) {
      distinct++;
      if (L.same(L.compose(f, hs[i]), L.compose(f, hs[j]))) fooled++;
    }
    return { arrows: hs.length, distinct, fooled };
  };
  const isInjective = f => new Set(f).size === f.length;
  // Sorts the points of C by what happens there.
  const comparePoints = (f, h1, h2) => h1.map((a, z) => (a === h2[z] ? 'same' : f[a] === f[h2[z]] ? 'fooled' : 'noticed'));

  const TYPES = { Empty: [], Unit: ['()'], Bool: ['true', 'false'], Color: ['red', 'green', 'blue'] };
  const count = (src, tgt) => [...L.functions(TYPES[src].length, TYPES[tgt].length)].length;
  // Why there are that many functions src -> tgt.
  const why = (src, tgt) => {
    const n = TYPES[src].length, m = TYPES[tgt].length;
    if (!n) return `<code>Empty</code> has no values, so the form has no questions, and a form without questions is complete. There is exactly one such form, hence exactly one function. ${m ? `Lean calls it <code>Empty.elim</code>, Haskell <code>absurd</code>.` : 'It is the identity on <code>Empty</code>.'}`;
    if (!m) return `There ${n === 1 ? 'is a question' : 'are questions'}, but <code>Empty</code> offers no permitted answer. The form can never be completed, so there is no function at all.`;
    if (m === 1) return `Every question has only one permitted answer, so there is only one way to fill in the form.${n === 1 ? ' This function is the identity on <code>Unit</code>.' : ' The input is ignored.'}`;
    if (n === 1) return `One question, so a function is settled by its one answer. There are as many functions as values of <code>${tgt}</code>: each function picks out one value.`;
    const product = Array(n).fill(m).join(' · ');
    return `${n} questions with ${m} permitted answers each, chosen independently: ${product} = ${m ** n}. ${m === 2 ? 'Since the answers are true and false, each function is a predicate: it says which inputs are in and which are out.' : n === 2 ? `A function out of <code>Bool</code> is an ordered pair of values: one for true, one for false.` : ''}`;
  };
  const lean = (src, answers, tgt) => {
    if (!TYPES[src].length) return 'fun v => nomatch v';
    const names = answers.map(a => TYPES[tgt][a]);
    if (src === 'Unit') return `fun () => ${dot(tgt, names[0])}`;
    return `fun ${TYPES[src].map((x, i) => `| .${x} => ${dot(tgt, names[i])}`).join(' ')}`;
  };
  const dot = (type, name) => (type === 'Unit' ? name : `.${name}`);
  return { monoCount, isInjective, comparePoints, TYPES, count, why, lean };
})();

(() => {
  const { register, mount, button, drawSets, list, verdict } = window.CatsUI, L = window.CatsLogic, M = window.CatsLogic2_2;

  register('x2_2-mono', root => {
    const presets = { 'f collapses two points': [3, [0, 0, 2]], 'f is injective': [3, [1, 0, 2]], 'f is injective, but misses a point': [4, [0, 1, 3]], 'f is constant': [3, [1, 1, 1]] };
    let nB, f, h, sel = null, which, active = 0, counts = false;
    const load = n => { which = n; [nB, f] = presets[n]; h = [[0, 2], [0, 2]]; sel = null; counts = false; };
    load('f collapses two points');
    const sub = (l, i) => l + '₁₂₃₄'[i], x = i => sub('x', i), y = i => sub('y', i), z = i => sub('z', i);
    mount(root, () => {
      const nC = h[0].length, inj = M.isInjective(f), at = M.comparePoints(f, h[0], h[1]);
      const pts = k => at.flatMap((s, i) => (s === k ? [i] : []));
      const fooled = pts('fooled'), noticed = pts('noticed');
      const c1 = L.compose(f, h[0]), c2 = L.compose(f, h[1]);
      const arrows = [...f.map((t, i) => ({ from: [1, i], to: [2, t], cls: 'a' })), ...h.flatMap((q, k) => q.map((t, i) => ({ from: [0, i], to: [1, t], cls: k ? 'c' : 'b', shift: k ? 5 : -5 })))];
      const cell = (p, q, n) => [p, q].map(v => `<td class="${p === q ? '' : 'clash'}">${n(v)}</td>`).join('');
      const result = noticed.length
        ? `The composites differ at ${list(noticed.map(z))}, so f noticed that h₁ and h₂ are different.${fooled.length ? ` (At ${list(fooled.map(z))} alone it would have been fooled.)` : ''}`
        : fooled.length ? `<b class="ok">You fooled f.</b> h₁ ≠ h₂, yet f ∘ h₁ = f ∘ h₂. ${fooled.map(i => `The point ${z(i)} goes to ${x(h[0][i])} or to ${x(h[1][i])}, and f sends both to ${y(c1[i])}.`).join(' ')} This one pair is a complete proof that f is not mono.`
        : `The composites agree, but so do h₁ and h₂ themselves, which proves nothing. Make them different without disturbing the composites. ${inj ? 'If you cannot, ask why: does f send any two different points to the same place?' : 'Which points of A does f send to the same place?'}`;
      let table = '';
      if (counts) table = `<div class="table"><table><tr><th>Size of C</th><th>Functions C → A</th><th>Pairs with h₁ ≠ h₂</th><th>Pairs that fool f</th></tr>${[0, 1, 2, 3].map(n => { const r = M.monoCount(f, n); return `<tr><td>${n}</td><td>${r.arrows}</td><td>${r.distinct}</td><td class="${r.fooled ? 'clash' : ''}">${r.fooled}</td></tr>`; }).join('')}</table></div>
<p>${inj ? 'No pair fools f at any of these sizes. The definition asks for this at <em>every</em> C, which takes a proof.' : 'The empty set is useless as a test object, because only one function leaves it. But a single point is already enough to catch f. For epi you needed two.'}</p>`;
      return `<h4>Can you fool f from the other side?</h4>
<p>Goal: make h₁ and h₂ different while keeping f ∘ h₁ = f ∘ h₂. Choose which h to edit, then click a point of C and its new target in A.</p>
<div class="bar">${Object.keys(presets).map(k => button(k, k === which, `data-act="load:${k}"`)).join('')}</div>
<div class="bar">${button('Edit h₁ (blue)', active === 0, 'data-act="h0"')}${button('Edit h₂ (green, dashed)', active === 1, 'data-act="h1"')}${button(nC === 2 ? 'Use only one point in C' : 'Use two points in C', null, 'data-act="size"')}</div>
${drawSets([{ name: 'C', items: h[0].map((_, i) => z(i)) }, { name: 'A', items: f.map((_, i) => x(i)) }, { name: 'B', items: Array.from({ length: nB }, (_, i) => y(i)) }], arrows, c => c < 2, sel)}
<div class="cols" style="grid-template-columns:repeat(auto-fit,minmax(12rem,1fr))"><div class="table"><table><tr><th>on C</th><th>h₁</th><th>h₂</th></tr>${h[0].map((_, i) => `<tr><td>${z(i)}</td>${cell(h[0][i], h[1][i], x)}</tr>`).join('')}</table></div>
<div class="table"><table><tr><th>on C</th><th>f ∘ h₁</th><th>f ∘ h₂</th></tr>${h[0].map((_, i) => `<tr><td>${z(i)}</td>${cell(c1[i], c2[i], y)}</tr>`).join('')}</table></div></div>
<p aria-live="polite">${result}</p>
<div class="bar">${button(counts ? 'Hide the count' : 'Try every h₁ and h₂', null, 'data-act="count"')}</div>${table}`;
    }, d => {
      if (d.act === 'count') return void (counts = !counts);
      if (d.act === 'size') { h = h.map(q => (q.length === 2 ? [q[0]] : [q[0], 2])); sel = null; return; }
      if (d.act === 'h0' || d.act === 'h1') return void (active = +d.act[1]);
      if (d.act) return load(d.act.slice(5));
      const [c, i] = d.dot.split(',').map(Number);
      if (c === 0) sel = sel?.[1] === i ? null : [0, i];
      else if (sel) h[active][sel[1]] = i; else return false;
    });
  });

  register('x2_2-form', root => {
    const T = M.TYPES, names = Object.keys(T);
    let src = 'Bool', tgt = 'Color', ans = [null, null], seen = new Set(['Bool,Color']), all = false;
    mount(root, () => {
      const qs = T[src], opts = T[tgt], open = ans.filter(a => a === null).length, done = !open, n = M.count(src, tgt);
      const code = t => `<code>${t}</code>`;
      const grid = `<div class="table"><table class="grid-table"><tr><th>from ↓ to →</th>${names.map(t => `<th scope="col">${code(t)}</th>`).join('')}</tr>${names.map(s => `<tr><th scope="row">${code(s)}</th>${names.map(t => { const k = `${s},${t}`, on = s === src && t === tgt; return `<td>${button(seen.has(k) ? M.count(s, t) : '?', on, `data-act="open:${k}" aria-label="functions from ${s} to ${t}: ${seen.has(k) ? M.count(s, t) : 'not opened yet'}"`)}</td>`; }).join('')}</tr>`).join('')}</table></div>`;
      const form = qs.length
        ? `<div class="table"><table>${qs.map((q, i) => `<tr><th scope="row">f(${q}) =</th><td><div class="bar" style="margin:0">${opts.length ? opts.map((o, j) => button(o, ans[i] === j, `data-act="ans:${i},${j}" aria-label="f(${q}) = ${o}"`)).join('') : '<span class="no">no permitted answer</span>'}</div></td></tr>`).join('')}</table></div>`
        : '<p><em>This form has no questions.</em></p>';
      const status = done
        ? `${verdict(true, `<b>Complete:</b> ${qs.length ? (qs.length === 1 ? 'the only question is answered' : `all ${qs.length} questions are answered`) : 'all 0 of 0 questions are answered'}. So this is a function ${code(`${src} → ${tgt}`)}.`)} In Lean: ${code(M.lean(src, ans, tgt).replace(/>/g, '&gt;'))}`
        : verdict(false, opts.length ? `<b>Not a function yet:</b> ${qs.length === 1 ? 'the question is still open' : `${open} of ${qs.length} questions ${open === 1 ? 'is' : 'are'} still open`}. A function must be total.` : `<b>Not a function, and never will be:</b> the ${qs.length === 1 ? 'question' : 'questions'} cannot be answered.`);
      const rows = [...L.functions(qs.length, opts.length)];
      const listing = !all ? '' : !n ? '<p>There is nothing to list.</p>'
        : !qs.length ? '<p>The list has one entry: the function with an empty table.</p>'
        : `<div class="table" tabindex="0" style="max-height:17rem;overflow:auto"><table><tr><th></th>${qs.map(q => `<th scope="col">f(${q})</th>`).join('')}</tr>${rows.map((r, i) => `<tr><td>${i + 1}</td>${r.map(v => `<td class="${L.same(r, ans) ? 'hot' : ''}">${opts[v]}</td>`).join('')}</tr>`).join('')}</table></div>`;
      return `<h4>A function is a completed form</h4>
<p>The form has one question for each value of the source type. The permitted answers are the values of the target type. Pick a cell, <b>guess how many different completed forms there are</b>, and fill one in.</p>
${grid}
<div class="bar">${button('Show all the numbers', null, 'data-act="reveal"')}</div>
<p><b>Form for ${code(`f : ${src} → ${tgt}`)}</b></p>${form}
<p aria-live="polite">${status}</p>
<p><b>${n === 1 ? 'There is exactly 1 function' : n ? `There are ${n} functions` : 'There are 0 functions'} ${code(`${src} → ${tgt}`)}.</b> ${M.why(src, tgt)}</p>
<div class="bar">${button(all ? 'Hide the list' : 'List them all', null, 'data-act="all"')}</div>${listing}`;
    }, d => {
      if (d.act === 'all') return void (all = !all);
      if (d.act === 'reveal') { for (const s of names) for (const t of names) seen.add(`${s},${t}`); return; }
      if (d.act.startsWith('open:')) { [src, tgt] = d.act.slice(5).split(','); seen.add(`${src},${tgt}`); ans = T[src].map(() => null); return; }
      const [i, j] = d.act.slice(4).split(',').map(Number);
      ans[i] = ans[i] === j ? null : j;
    });
  });

  // A quiz with its own buckets: {buckets: {key: label}, items: [{text, answer, why}]}
  register('x2_2-sort', (root, { title, intro, buckets, items }) => {
    let i = 0, answer = null, right = 0, done = false;
    mount(root, () => {
      if (done) return `<h4>${title}</h4><p>You got ${right} of ${items.length}.</p><div class="bar">${button('Start again', null, 'data-act="reset"')}</div>`;
      const q = items[i];
      return `<div class="quiz"><h4>${title} (${i + 1} of ${items.length})</h4><p>${intro}</p><blockquote><code>${q.text}</code></blockquote>
<div class="bar">${Object.entries(buckets).map(([k, n]) => button(n, answer === k, `data-act="say:${k}"${answer ? ' disabled' : ''}`)).join('')}</div>
<div aria-live="polite">${answer ? `<p>${answer === q.answer ? '<span class="ok">✓ Right.</span>' : `<span class="no">✗ It is a ${buckets[q.answer].toLowerCase()}.</span>`} ${q.why}</p><div class="bar">${button(i + 1 < items.length ? 'Next' : 'See result', null, 'data-act="next"')}</div>` : ''}</div></div>`;
    }, d => {
      if (d.act === 'reset') { i = right = 0; answer = null; done = false; }
      else if (d.act === 'next') { answer = null; if (++i === items.length) done = true; }
      else if (d.act.startsWith('say:')) { answer = d.act.slice(4); if (answer === items[i].answer) right++; }
    });
  });
})();
