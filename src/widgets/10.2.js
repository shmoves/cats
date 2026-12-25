// Interactive parts of Lecture 10.2. The logic is on CatsLogic10_2 and tested in test/10.2.test.mjs.
window.CatsLogic10_2 = (() => {
  /* ---------- Rewriting the laws ---------- */
  const OPS = [
    { key: 'join', name: 'joining strings', M: 'strings', mu: (x, y) => x + y, eta: '', vals: ['ab', 'c', '', 'de'] },
    { key: 'plus', name: 'addition', M: 'ℤ', mu: (x, y) => x + y, eta: 0, vals: [5, 3, 0, 2] },
    { key: 'minus', name: 'subtraction', M: 'ℤ', mu: (x, y) => x - y, eta: 0, vals: [5, 3, 0, 2] },
    { key: 'mean', name: 'the average', M: 'ℚ', mu: (x, y) => (x + y) / 2, eta: 0, vals: [8, 4, 0, 2] },
    { key: 'left', name: '“keep the first”', M: 'ℕ', mu: x => x, eta: 0, vals: [5, 3, 0, 2] },
  ];
  // Each law as its two chains of values: every step is [arrow, value].
  const run = (op, law, x, y, z) => {
    const { mu, eta } = op, P = (a, b) => ({ pair: [a, b] }), U = { unit: true };
    if (law === 'assoc') {
      const xy = mu(x, y), yz = mu(y, z);
      return [[[null, P(P(x, y), z)], ['μ × id', P(xy, z)], ['μ', mu(xy, z)]],
        [[null, P(P(x, y), z)], ['α', P(x, P(y, z))], ['id × μ', P(x, yz)], ['μ', mu(x, yz)]]];
    }
    if (law === 'left') return [[[null, P(U, x)], ['η × id', P(eta, x)], ['μ', mu(eta, x)]], [[null, P(U, x)], ['λ', x]]];
    return [[[null, P(x, U)], ['id × η', P(x, eta)], ['μ', mu(x, eta)]], [[null, P(x, U)], ['ρ', x]]];
  };
  const end = chain => chain[chain.length - 1][1];
  const holdsAt = (op, law, x, y, z) => { const [l, r] = run(op, law, x, y, z); return end(l) === end(r); };
  const lawHolds = (op, law) => op.vals.every(x => op.vals.every(y => op.vals.every(z => holdsAt(op, law, x, y, z))));

  /* ---------- Endofunctors of the order lo ≤ hi ---------- */
  // A functor is a monotone map, given as [image of lo, image of hi] with lo = 0, hi = 1.
  const FUNCTORS = { L: [0, 0], I: [0, 1], H: [1, 1] };
  const nameOf = f => Object.keys(FUNCTORS).find(k => FUNCTORS[k].join() === f.join());
  const leq = (f, g) => f.every((v, i) => v <= g[i]);
  const TENSORS = {
    comp: { name: 'composition ∘', sign: '∘', unit: 'I', of: (g, f) => f.map(v => g[v]) },
    min: { name: 'pointwise minimum ∧', sign: '∧', unit: 'H', of: (g, f) => g.map((v, i) => Math.min(v, f[i])) },
    max: { name: 'pointwise maximum ∨', sign: '∨', unit: 'L', of: (g, f) => g.map((v, i) => Math.max(v, f[i])) },
  };
  const tensor = (t, g, f) => nameOf(TENSORS[t].of(FUNCTORS[g], FUNCTORS[f]));
  const monoidAt = (t, T) => ({ TT: tensor(t, T, T), mu: leq(FUNCTORS[tensor(t, T, T)], FUNCTORS[T]), eta: leq(FUNCTORS[TENSORS[t].unit], FUNCTORS[T]) });

  return { OPS, run, end, holdsAt, lawHolds, FUNCTORS, TENSORS, leq, tensor, monoidAt };
})();

(() => {
  const L = window.CatsLogic10_2, { register, mount, button, verdict } = window.CatsUI;
  const show = v => (v?.pair ? `(${v.pair.map(show).join(', ')})` : v?.unit ? '()' : typeof v === 'string' ? `"${v}"` : String(v).replace('-', '−'));

  const LAWS = {
    assoc: { name: 'Associativity', steps: [
      ['(x · y) · z = x · (y · z)', 'The law as you know it from algebra. It speaks about three elements.'],
      ['μ(μ(x, y), z) = μ(x, μ(y, z))', 'The dot between two elements is written as a function μ that takes one pair.'],
      ['μ((μ × id)((x, y), z)) = μ((id × μ)(x, (y, z)))', 'The first multiplication happens inside a pair, while the other half waits. “Do μ here and nothing there” is one function on pairs, μ × id.'],
      ['μ((μ × id)((x, y), z)) = μ((id × μ)(α((x, y), z)))', 'The two sides started from different things. The function α moves the brackets, so now both sides start from the same thing.'],
      ['μ ∘ (μ × id) = μ ∘ (id × μ) ∘ α', 'Both sides do something to every ((x, y), z). Functions that agree everywhere are equal, so the elements can be dropped.'],
      ['μ ∘ (μ ⊗ id) = μ ∘ (id ⊗ μ) ∘ α', 'This step comes later in the chapter. We never used that × makes pairs. We used that it combines two objects and also two arrows, and that there is an α. So any tensor will do.'],
    ] },
    left: { name: 'Left unit', steps: [
      ['e · x = x', 'The law as you know it from algebra. It speaks about a special element e.'],
      ['μ(e, x) = x', 'The dot is written as a function μ that takes one pair.'],
      ['μ(η(()), x) = x', 'The special element e is replaced by a function η that picks it: η(()) = e.'],
      ['μ((η × id)((), x)) = λ((), x)', 'Both sides now start from the same thing, the pair ((), x). On the right, λ throws the () away.'],
      ['μ ∘ (η × id) = λ', 'Both sides do something to every ((), x). So the elements can be dropped.'],
      ['μ ∘ (η ⊗ id) = λ', 'This step comes later in the chapter. Any tensor with a unit object and a λ will do.'],
    ] },
    right: { name: 'Right unit', steps: [
      ['x · e = x', 'The law as you know it from algebra. It speaks about a special element e.'],
      ['μ(x, e) = x', 'The dot is written as a function μ that takes one pair.'],
      ['μ(x, η(())) = x', 'The special element e is replaced by a function η that picks it: η(()) = e.'],
      ['μ((id × η)(x, ())) = ρ(x, ())', 'Both sides now start from the same thing, the pair (x, ()). On the right, ρ throws the () away.'],
      ['μ ∘ (id × η) = ρ', 'Both sides do something to every (x, ()). So the elements can be dropped.'],
      ['μ ∘ (id ⊗ η) = ρ', 'This step comes later in the chapter. Any tensor with a unit object and a ρ will do.'],
    ] },
  };
  const NEEDS = ['a set with an operation', 'a set with a function on pairs', 'sets, functions and pairs', 'sets, functions and pairs',
    'any category with products and a terminal object', 'any monoidal category'];

  register('x10_2-rewrite', root => {
    let law = 'assoc', k = 0, op = L.OPS[0], v = [0, 1, 3];
    const val = i => op.vals[v[i]];
    const draw = mount(root, () => {
      const { name, steps } = LAWS[law], [eq, why] = steps[k], chains = L.run(op, law, val(0), val(1), val(2)), [l, r] = chains.map(L.end), good = l === r;
      const chain = (c, side) => `<li><b>${side}</b> ${c.map(([f, x]) => `${f ? ` —${f}→ ` : ''}<code>${show(x)}</code>`).join('')}</li>`;
      const pick = (n, i) => `<label>${n} = <select data-pick="${i}" aria-label="value of ${n}">${op.vals.map((x, j) => `<option value="${j}"${j === v[i] ? ' selected' : ''}>${show(x)}</option>`).join('')}</select></label>`;
      const always = L.lawHolds(op, law);
      return `<h4>From elements to arrows, one step at a time</h4>
<p>Choose a law, then press <b>Next step</b>. Below, the same law runs on real values.</p>
<div class="bar">${Object.entries(LAWS).map(([key, q]) => button(q.name, key === law, `data-act="law:${key}"`)).join('')}</div>
<p style="font-size:1.15rem;overflow-x:auto;white-space:nowrap" aria-live="polite">${eq}</p>
<p><b>${k ? `Step ${k} of 5.` : 'Start.'}</b> ${why}</p><p><b>Makes sense in:</b> ${NEEDS[k]}.${k < 4 ? ' It still mentions elements.' : ' It mentions no elements.'}</p>
<div class="bar">${button('Previous step', null, `data-act="prev"${k ? '' : ' disabled'}`)}${button('Next step', null, `data-act="next"${k < 5 ? '' : ' disabled'}`)}</div>
<div class="bar"><label>Operation: <select data-pick="op" aria-label="operation">${L.OPS.map((o, i) => `<option value="${i}"${o === op ? ' selected' : ''}>${o.name}</option>`).join('')}</select></label>${pick('x', 0)}${law === 'assoc' ? pick('y', 1) + pick('z', 2) : ''}</div>
<ul class="checks" aria-live="polite">${chain(chains[0], 'Left side:')}${chain(chains[1], 'Right side:')}
<li>${verdict(good, good ? `The two sides meet at <code>${show(l)}</code>.${always ? ' With this operation they do for every choice in the menus.' : ' That is luck: with other values they do not.'}` : `The two sides end at <code>${show(l)}</code> and <code>${show(r)}</code>. So ${op.name}${law === 'assoc' ? '' : `, with ${show(op.eta)} chosen as e,`} breaks this law.`)}</li></ul>
${k > 3 ? `<p>The values are now only a <em>test</em> of the law in one category, that of sets with pairs. The equation itself no longer mentions them.</p>` : ''}`;
    }, d => {
      if (d.act === 'next') k = Math.min(5, k + 1); else if (d.act === 'prev') k = Math.max(0, k - 1);
      else if (d.act?.startsWith('law:')) law = d.act.slice(4); else return false;
    });
    root.addEventListener('change', e => {
      const p = e.target.dataset.pick;
      if (p === undefined) return;
      if (p === 'op') op = L.OPS[+e.target.value]; else v[+p] = +e.target.value;
      draw(); root.querySelector(`[data-pick="${p}"]`).focus();
    });
  });

  register('x10_2-tiny', root => {
    let t = 'comp', T = 'H';
    const about = { L: 'always lo', I: 'changes nothing', H: 'always hi' };
    mount(root, () => {
      const { name, sign, unit } = L.TENSORS[t], m = L.monoidAt(t, T), ok = m.mu && m.eta, all = Object.keys(L.FUNCTORS).filter(F => { const q = L.monoidAt(t, F); return q.mu && q.eta; });
      const row = G => `<tr><th scope="row">${G}</th>${Object.keys(L.FUNCTORS).map(F => `<td class="${G === T && F === T ? 'hot' : ''}">${L.tensor(t, G, F)}</td>`).join('')}</tr>`;
      return `<h4>The whole sentence on a tiny category</h4>
<p>The category is lo ≤ hi. It has three endofunctors: ${Object.entries(about).map(([F, s]) => `<b>${F}</b> (${s})`).join(', ')}. Between them there is an arrow exactly when the first is pointwise below the second: L → I → H. Choose a tensor and an endofunctor T.</p>
<div class="bar" role="group" aria-label="Tensor">${Object.entries(L.TENSORS).map(([key, q]) => button(q.name, key === t, `data-act="t:${key}"`)).join('')}</div>
<div class="bar" role="group" aria-label="Endofunctor T">${Object.keys(about).map(F => button(`T = ${F}`, F === T, `data-act="T:${F}"`)).join('')}</div>
<div class="cols"><div class="table"><table class="grid-table"><tr><th>G ${sign} F</th>${Object.keys(about).map(F => `<th scope="col">F = ${F}</th>`).join('')}</tr>${Object.keys(about).map(row).join('')}</table></div>
<ul class="checks" aria-live="polite"><li><b>Unit of ${name}:</b> ${unit}. Its row and its column in the table repeat the headings.</li>
<li>${verdict(m.eta, `η : ${unit} → ${T}. ${m.eta ? 'This arrow exists.' : `There is no such arrow, since ${unit} is not below ${T}.`}`)}</li>
<li>${verdict(m.mu, `μ : ${T} ${sign} ${T} → ${T}, that is, ${m.TT} → ${T}. ${m.mu ? 'This arrow exists.' : 'There is no such arrow.'}`)}</li>
<li>${ok ? `<b>${T} is a monoid for ${name}</b>${t === 'comp' ? ', so it is a monad' : ', which does not make it a monad'}. The three laws hold because two arrows with the same ends are equal here.` : `<b>${T} is not a monoid for ${name}</b>${t === 'comp' ? ', so it is no monad' : ''}.`}</li></ul></div>
<p>With this tensor, the monoids among the three are: <b>${all.join(', ')}</b>.</p>`;
    }, d => { if (d.act?.startsWith('t:')) t = d.act.slice(2); else if (d.act?.startsWith('T:')) T = d.act.slice(2); else return false; });
  });

})();
