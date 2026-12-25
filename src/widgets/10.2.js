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

  /* ---------- Candidates for μ on lists ---------- */
  const flat = xss => xss.reduce((a, b) => [...a, ...b], []);
  const MUS = [
    { key: 'flat', name: 'flatten', code: 'join all inner lists', mu: flat },
    { key: 'first', name: 'keep the first', code: 'return the first inner list, or [] if there is none', mu: xss => xss[0] ?? [] },
    { key: 'back', name: 'flatten from the back', code: 'join the inner lists, last one first', mu: xss => flat([...xss].reverse()) },
    { key: 'strict', name: 'all or nothing', code: 'join all inner lists, but return [] if one of them is empty', mu: xss => (xss.some(xs => !xs.length) ? [] : flat(xss)) },
  ];
  const same = (a, b) => JSON.stringify(a) === JSON.stringify(b);
  const paths = (mu, xsss) => { const outer = mu(xsss), inner = xsss.map(mu); return { outer, inner, viaOuter: mu(outer), viaInner: mu(inner) }; };
  const units = (mu, xs) => { const out = [xs], inn = xs.map(x => [x]); return { out, inn, left: mu(out), right: mu(inn) }; };
  const listsOver = (items, n) => { let layer = [[]], all = [[]]; for (let i = 0; i < n; i++) { layer = layer.flatMap(xs => items.map(x => [...xs, x])); all = all.concat(layer); } return all; };
  const size = v => (Array.isArray(v) ? 1 + v.reduce((s, x) => s + size(x), 0) : 1);
  let cache = null;
  const small = () => cache ??= (() => { const one = listsOver([1, 2], 2), two = listsOver(one, 2), three = listsOver(two, 2); return [one, three.sort((a, b) => size(a) - size(b))]; })();
  // The smallest counterexample to each law among small nested lists, or null.
  const search = mu => {
    const [one, three] = small();
    return { assoc: three.find(v => { const p = paths(mu, v); return !same(p.viaOuter, p.viaInner); }) ?? null,
      left: one.find(xs => !same(units(mu, xs).left, xs)) ?? null, right: one.find(xs => !same(units(mu, xs).right, xs)) ?? null };
  };
  return { OPS, run, end, holdsAt, lawHolds, FUNCTORS, TENSORS, leq, tensor, monoidAt, MUS, paths, units, same, search };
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

  // Brackets are coloured by the layer they came from: 0 outer, 1 middle, 2 inner.
  const COLOUR = ['var(--set)', 'var(--cat)', 'var(--good)'];
  const paint = (v, layers) => (Array.isArray(v) ? `<b style="color:${COLOUR[layers[0]]}">[</b>${v.map(x => paint(x, layers.slice(1))).join(', ')}<b style="color:${COLOUR[layers[0]]}">]</b>` : v);
  const code = (v, layers) => `<code style="white-space:nowrap">${paint(v, layers)}</code>`;
  const START = [[[[1, 2], [3]], [[4]]], [[[1], []], [[2, 3]]], [[], [[1]]], [[[1], [2]], [[3], [4]]]];
  const FOUND = {}, found = k => (FOUND[k] ??= L.search(L.MUS[k].mu)); // searched when first shown

  register('x10_2-list', root => {
    let k = 0, law = 'assoc', i = 0, extra = null;
    mount(root, () => {
      const { mu, name, code: says } = L.MUS[k], f = found(k);
      const inputs = START, v = extra ?? (law === 'assoc' ? inputs[i] : [1, 2, 3]);
      const NAMES = { assoc: 'Associativity', left: 'Unit outside (left)', right: 'Unit inside (right)' };
      let body, good;
      const line = (label, x, arrow, layers) => `<li><b>${label}</b> ${code(x, layers)}${arrow ? ` <span style="color:var(--soft)">${arrow}</span>` : ''}</li>`;
      if (law === 'assoc') {
        const p = L.paths(mu, v); good = L.same(p.viaOuter, p.viaInner);
        body = `<p>Start in T(T(T ℕ)): ${code(v, [0, 1, 2])}</p><div class="cols" style="grid-template-columns:repeat(auto-fit,minmax(13rem,1fr))">
<ul class="checks">${line('μ on the two outer layers', p.outer, '', [0, 2])}${line('then μ', p.viaOuter, '', [0])}</ul>
<ul class="checks">${line('μ inside each part, T μ', p.inner, '', [0, 1])}${line('then μ', p.viaInner, '', [0])}</ul></div>`;
      } else {
        const u = L.units(mu, v), left = law === 'left'; good = L.same(left ? u.left : u.right, v);
        body = `<p>Start in T ℕ: ${code(v, [0])}</p><ul class="checks">${line(left ? 'η around the whole list' : 'η around each entry, T η', left ? u.out : u.inn, '', [0, 1])}${line('then μ', left ? u.left : u.right, good ? 'the list we started with' : 'not the list we started with', [0])}</ul>`;
      }
      const verdictFor = key => `<li>${verdict(!f[key], `${NAMES[key]}: ${f[key] ? 'fails.' : 'no failure in any small list.'}`)} ${f[key] ? button('Show me', null, `data-act="see:${key}"`) : ''}</li>`;
      const sum = !f.assoc && !f.left && !f.right ? (k ? '<b>All three laws hold.</b> So this is another monad on the same functor List, with the same η (an exercise proves it). The functor alone does not determine the monad.' : '<b>All three laws hold.</b> This is the list monad. The theorems above prove the laws for lists of every size.')
        : '<b>So this μ does not make List a monoid,</b> although all types are right.';
      return `<h4>Is this μ a multiplication?</h4>
<p>T = List and η x = [x]. Choose a candidate for μ, which must turn a list of lists into a list. Brackets keep the colour of their layer: <b style="color:var(--set)">outer</b>, <b style="color:var(--cat)">middle</b>, <b style="color:var(--good)">inner</b>.</p>
<div class="bar" role="group" aria-label="Candidate for μ">${L.MUS.map((m, j) => button(m.name, j === k, `data-act="mu:${j}"`)).join('')}</div>
<p><b>${name}:</b> ${says}.</p>
<div class="bar" role="group" aria-label="Law">${Object.entries(NAMES).map(([key, n]) => button(n, key === law, `data-act="law:${key}"`)).join('')}${law === 'assoc' ? button('Another list', null, 'data-act="more"') : ''}</div>
<div aria-live="polite" style="overflow-x:auto">${body}<p>${verdict(good, good ? (law === 'assoc' ? 'Both ways give the same list.' : 'Adding a layer and removing it again changed nothing.') : law === 'assoc' ? 'The two ways give different lists.' : 'Adding a layer and removing it again changed the list.')}</p></div>
<ul class="checks">${['assoc', 'left', 'right'].map(verdictFor).join('')}<li>${sum}</li></ul>`;
    }, d => {
      const [a, b] = (d.act ?? '').split(':');
      if (a === 'mu') { k = +b; extra = null; } else if (a === 'law') { law = b; extra = null; } else if (a === 'more') { i = extra ? 0 : (i + 1) % START.length; extra = null; }
      else if (a === 'see') { law = b; extra = found(k)[b]; } else return false;
    });
  });
})();
