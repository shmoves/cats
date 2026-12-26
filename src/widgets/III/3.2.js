// Lecture III 3.2: monad algebras. Pure logic first, tested in test/III/3.2.test.mjs.
window.CatsLogicIII3_2 = (() => {
  /* ---- Pulling and sliding: the monad laws of a strip ---- */
  const FUN = 'functor L : C -> D\nfunctor R : D -> C\n';
  const MOVES = { open: 'Open T into the strip R L', snakeL: 'Pull the snake of L', snakeR: 'Pull the snake of R', slide: 'Slide one ε past the other' };
  const NOT_OPEN = 'There are no strings L and R in this picture yet. In the language of T, the law is what we want to prove, so nothing may be pulled so far.';
  const LAWS = [
    { id: 'inside', name: 'unit inside: μ · (T ⋆ η)', steps: [
      { pic: 'start T\nT [η: -> T]\n[μ: T T -> T]', formula: 'μ · (T ⋆ η)', move: 'open', why: 'T = R L. The dot η is the unit of the adjunction, and μ is R ⋆ ε ⋆ L.',
        wrong: { snakeL: NOT_OPEN, snakeR: NOT_OPEN, slide: NOT_OPEN } },
      { pic: `${FUN}start R L\nR L [η: -> R L]\nR [ε: L R -> ] L`, formula: '(R ⋆ ε ⋆ L) · (R ⋆ L ⋆ η)', move: 'snakeL', why: 'The string R on the far left touches no dot. What remains is (ε ⋆ L) · (L ⋆ η), and that is the identity on L.',
        wrong: { open: 'The strips are open already.', snakeR: 'Follow the bent string from the bottom. It starts as L, not as R. So it is the other snake.', slide: 'There is only one ε here. And η cannot slide past it either: the two are joined by the string R.' } },
      { pic: `${FUN}start R L`, formula: 'the identity on R L', done: 'Used: the snake of L, once. The string R only stood beside it. So the identity transformation of T is left, which is what the law says.' } ] },
    { id: 'outside', name: 'unit outside: μ · (η ⋆ T)', steps: [
      { pic: 'start T\n[η: -> T] T\n[μ: T T -> T]', formula: 'μ · (η ⋆ T)', move: 'open', why: 'T = R L. The dot η is the unit of the adjunction, and μ is R ⋆ ε ⋆ L.',
        wrong: { snakeL: NOT_OPEN, snakeR: NOT_OPEN, slide: NOT_OPEN } },
      { pic: `${FUN}start R L\n[η: -> R L] R L\nR [ε: L R -> ] L`, formula: '(R ⋆ ε ⋆ L) · (η ⋆ R ⋆ L)', move: 'snakeR', why: 'The string L on the far right touches no dot. What remains is (R ⋆ ε) · (η ⋆ R), and that is the identity on R.',
        wrong: { open: 'The strips are open already.', snakeL: 'Follow the bent string from the bottom. It starts as R, not as L. So it is the other snake.', slide: 'There is only one ε here. And η cannot slide past it either: the two are joined by the string L.' } },
      { pic: `${FUN}start R L`, formula: 'the identity on R L', done: 'Used: the snake of R, once. The string L only stood beside it. The identity transformation of T is left.' } ] },
    { id: 'assoc', name: 'associativity: μ · (μ ⋆ T)', steps: [
      { pic: 'start T T T\n[μ: T T -> T] T\n[μ: T T -> T]', formula: 'μ · (μ ⋆ T)', move: 'open', why: 'Three strips next to each other, so six strings. Each μ is one dot ε between two strips.',
        wrong: { snakeL: NOT_OPEN, snakeR: NOT_OPEN, slide: NOT_OPEN } },
      { pic: `${FUN}start R L R L R L\nR [ε: L R -> ] L R L\nR [ε: L R -> ] L`, formula: '(R ⋆ ε ⋆ L) · (R ⋆ ε ⋆ L ⋆ R ⋆ L)', move: 'slide', why: 'The two dots share no string. By the interchange law, the one on the right may as well come first.',
        wrong: { open: 'The strips are open already.', snakeL: 'A snake needs an η and an ε. There is no η in this picture.', snakeR: 'A snake needs an η and an ε. There is no η in this picture.' } },
      { pic: `${FUN}start R L R L R L\nR L R [ε: L R -> ] L\nR [ε: L R -> ] L`, formula: '(R ⋆ ε ⋆ L) · (R ⋆ L ⋆ R ⋆ ε ⋆ L) = μ · (T ⋆ μ)', done: 'Used: the interchange law, once, and no snake at all. The dot on the right now comes first. Close the strips again, and you read the other side of the law.' } ] },
  ];

  /* ---- Fair evaluators ---- */
  const sum = xs => xs.reduce((a, b) => a + b, 0);
  const gcd = (a, b) => (b ? gcd(b, a % b) : a);
  const E = (id, name, empty, f, unit, mult, why1, why2, bad1, bad2) => ({ id, name, empty, f, unit, mult, why1, why2, bad1, bad2 });
  // unit, mult: do the laws hold for all lists of natural numbers? bad1, bad2: a value that shows a failure.
  const EVALS = [
    E('sum', 'sum', 0, sum, true, true, 'One number adds up to itself.', 'Adding in groups or all at once gives the same total. An empty group adds 0.'),
    E('product', 'product', 1, xs => xs.reduce((a, b) => a * b, 1), true, true, 'A product with one factor is that factor.', 'Multiplying in groups gives the same product. An empty group contributes the factor 1.'),
    E('largest', 'largest (0 if empty)', 0, xs => Math.max(0, ...xs), true, true, 'The largest of one number is that number.', 'The largest of the group winners is the overall winner. An empty group sends 0, and 0 beats nobody.'),
    E('smallest', 'smallest (0 if empty)', 0, xs => (xs.length ? Math.min(...xs) : 0), true, false, 'The smallest of one number is that number.', 'An empty group sends 0, and this 0 beats all the real numbers. After flattening, the empty group is not there.', null, [[], [3]]),
    E('first', 'first (0 if empty)', 0, xs => xs[0] ?? 0, true, false, 'The first of one entry is that entry.', 'If the first group is empty, it sends its substitute 0, and the 0 is now the first entry.', null, [[], [3]]),
    E('nonzero', 'first that is not 0', 0, xs => xs.find(x => x !== 0) ?? 0, true, true, 'For [x] with x ≠ 0 the answer is x. For [0] there is no such entry, so the answer is 0, which is right too.', 'An empty group sends 0, and entries 0 are skipped. This repairs “first”.'),
    E('average', 'average, rounded down', 0, xs => (xs.length ? Math.floor(sum(xs) / xs.length) : 0), true, false, 'The average of one number is that number.', 'A group sends its average but not its size. So a small group counts as much as a large one.', null, [[2, 4], [9]]),
    E('length', 'length', 0, xs => xs.length, false, false, 'It returns 1 for every one-entry list. It counts, and does not look at the value.', 'Inside first, it counts the groups. Flattened, it counts the numbers.', 42, [[7, 7]]),
    E('fee', 'sum, minus 2', -2, xs => sum(xs) - 2, false, false, 'It keeps 2 for itself, like the cheating evaluator of the lecture.', 'Inside first, every group pays the fee, and then the total pays once more.', 42, [[7]]),
    E('digit', 'last digit of the sum', 0, xs => sum(xs) % 10, false, true, 'It changes every number above 9.', 'Dropping the tens early or late does not change the last digit of a sum.', 42),
    E('zero', 'always 0', 0, () => 0, false, true, 'It forgets the number.', 'Both ways end with 0. Two routes can agree on a useless answer.', 42),
    E('gcd', 'greatest common divisor', 0, xs => xs.reduce(gcd, 0), true, true, 'The greatest divisor of one number is that number. (For 0 we set it to 0.)', 'Common divisors can be found group by group. An empty group sends 0, and every number divides 0.'),
  ];
  const show = x => (Array.isArray(x) ? `[${x.map(show).join(', ')}]` : String(x));
  const routes = (e, xss) => ({ flat: xss.flat(), flatEnd: e.f(xss.flat()), inner: xss.map(e.f), innerEnd: e.f(xss.map(e.f)) });

  /* ---- Arrows between adjunctions with the same monad: rolls in packs of 4 ---- */
  const range = n => Array.from({ length: n + 1 }, (_, i) => i), up = a => 4 * Math.ceil(a / 4);
  const ROLLS = range(8);
  const ADJ = [
    { id: 'K', name: 'Kleisli', about: 'rolls, with a ⇝ b if a ≤ T(b)', objs: range(8), leq: (a, b) => a <= up(b), L: a => a, R: up, unit: 'rolls' },
    { id: 'S', name: 'the shop', about: 'coins, with ≤', objs: range(8), leq: (a, b) => a <= b, L: a => 3 * Math.ceil(a / 4), R: c => 4 * Math.floor(c / 3), unit: 'coins' },
    { id: 'E', name: 'algebras', about: 'multiples of 4, with ≤', objs: [0, 4, 8], leq: (a, b) => a <= b, L: up, R: d => d, unit: 'rolls in full packs' },
  ];
  // What do the two conditions K ∘ L = L' and R' ∘ K = R leave for K(d)?
  const options = (A, B) => A.objs.map(d => {
    const forced = [...new Set(ROLLS.filter(a => A.L(a) === d).map(B.L))], from = ROLLS.filter(a => A.L(a) === d);
    const allowed = B.objs.filter(x => B.R(x) === A.R(d));
    return { d, from, forced, allowed, left: allowed.filter(x => forced.every(y => y === x)) };
  });
  const functors = (A, B) => {
    const opts = options(A, B); let out = [[]];
    for (const o of opts) out = out.flatMap(k => o.left.filter(x => k.every((y, j) =>
      (!A.leq(A.objs[j], o.d) || B.leq(y, x)) && (!A.leq(o.d, A.objs[j]) || B.leq(x, y)))).map(x => [...k, x]));
    return out;
  };
  return { MOVES, LAWS, EVALS, show, routes, up, ROLLS, ADJ, options, functors };
})();

(() => {
  if (!window.CatsUI) return;
  const L = window.CatsLogicIII3_2, { button, mount, verdict, register } = window.CatsUI;
  const by = (xs, id) => xs.find(x => x.id === id);

  register('x3_2-pull', root => {
    let law = 'inside', at = 0, said = null;
    mount(root, () => {
      const l = by(L.LAWS, law), s = l.steps[at];
      const trail = l.steps.slice(0, at).map(t => `<li><span class="ok">✓</span> <b>${L.MOVES[t.move]}.</b> ${t.why}</li>`).join('');
      return `<h4>Prove a monad law by hand</h4>
<p>Choose a law. Then choose the move that is allowed in the picture. Read the pictures from the bottom up.</p>
<div class="bar">${L.LAWS.map(x => button(x.name, x.id === law, `data-act="law:${x.id}"`)).join('')}</div>
<div style="display:grid;grid-template-columns:minmax(0,24rem);justify-content:center;justify-items:center">${window.CatsStrings.render(s.pic)}</div>
<div aria-live="polite"><p style="text-align:center"><b>${s.formula}</b></p>
${trail ? `<ul class="checks">${trail}</ul>` : ''}
${said ? `<p><span class="no">✗ ${L.MOVES[said]}:</span> ${s.wrong[said]}</p>` : ''}
${s.done ? `<p><b>Finished.</b> ${s.done}</p>` : ''}</div>
<div class="bar">${s.done ? button('Start this law again', null, 'data-act="law:' + law + '"') : Object.entries(L.MOVES).map(([k, n]) => button(n, null, `data-act="do:${k}"`)).join('')}</div>`;
    }, d => {
      const [a, v] = d.act.split(':');
      if (a === 'law') { law = v; at = 0; said = null; return; }
      if (v === by(L.LAWS, law).steps[at].move) { at++; said = null; } else said = v;
    });
  });

  register('x3_2-fair', root => {
    let id = 'first', x = 42, xss = [[2, 4], [9]], guess = {};
    mount(root, () => {
      const e = by(L.EVALS, id), s = L.show, r = L.routes(e, xss), one = e.f([x]), both = 'unit' in guess && 'mult' in guess, agree = r.flatEnd === r.innerEnd;
      const ask = (k, text) => `<div class="bar"><span>${text}</span>${button('always', guess[k] === true, `data-act="g:${k}:1"`)}${button('not always', guess[k] === false, `data-act="g:${k}:0"`)}</div>`;
      const truth = (k, name, why, bad) => `<li>${verdict(e[k], `<b>${name}: ${e[k] ? 'holds for all lists of natural numbers' : 'fails'}.</b> ${guess[k] === e[k] ? 'You were right.' : 'You guessed otherwise.'} ${why}${bad}`)}</li>`;
      const bad2 = e.bad2 && L.routes(e, e.bad2);
      return `<h4>Is this evaluator fair?</h4>
<p>Pick an evaluator, a function σ from lists of numbers to numbers. Try values on both laws. Then predict.</p>
<div class="bar">${L.EVALS.map(v => button(v.name, v.id === id, `data-act="e:${v.id}"`)).join('')}</div>
<p><b>First law.</b> Wrap a number, then evaluate:</p>
<div class="bar">${[42, 7, 0].map(v => button(v, v === x, `data-act="x:${v}"`)).join('')}<span aria-live="polite">${x} ↦ [${x}] ↦ <b class="${one === x ? 'ok' : 'no'}">${one}</b></span></div>
<p><b>Second law.</b> Build a list of lists. Numbers go into the last inner list.</p>
<div class="bar">${[0, 1, 2, 3, 9].map(v => button('+ ' + v, null, `data-act="n:${v}"${xss.length && xss.flat().length < 10 ? '' : ' disabled'} aria-label="append ${v}"`)).join('')}${button('new inner list', null, `data-act="new"${xss.length < 5 ? '' : ' disabled'}`)}${button('clear', null, 'data-act="clear"')}</div>
<div aria-live="polite"><div class="table"><table><tr><th>Route</th><th>start</th><th>one layer left</th><th>value</th></tr>
<tr><td>flatten first: μ, then σ</td><td>${s(xss)}</td><td>${s(r.flat)}</td><td class="${agree ? 'hot' : 'clash'}">${r.flatEnd}</td></tr>
<tr><td>inside first: T σ, then σ</td><td>${s(xss)}</td><td>${s(r.inner)}</td><td class="${agree ? 'hot' : 'clash'}">${r.innerEnd}</td></tr></table></div>
<p>${agree ? 'The routes agree on this value. That is not a proof: another value may tell them apart.' : 'The routes disagree. One such value is enough to refute the second law.'} (The empty list has the value ${e.empty} here.)</p></div>
${ask('unit', 'My prediction: the first law holds')}${ask('mult', 'The second law holds')}
<div aria-live="polite">${both ? `<ul class="checks">${truth('unit', 'First law', e.why1, e.unit ? '' : ` Example: [${e.bad1}] ↦ ${e.f([e.bad1])}.`)}${truth('mult', 'Second law', e.why2, e.mult ? '' : ` Example: ${s(e.bad2)} gives ${bad2.flatEnd} if flattened first, and ${bad2.innerEnd} if evaluated inside first.`)}<li>${e.unit && e.mult ? '<b>So σ is an algebra of the list monad.</b>' : '<b>So σ is an algebra of the functor List, and not of the monad.</b>'}</li></ul>` : '<p>Make both predictions to see the answer.</p>'}</div>`;
    }, d => {
      const [a, v, w] = d.act.split(':');
      if (a === 'e') { id = v; guess = {}; }
      else if (a === 'x') x = +v;
      else if (a === 'n') xss = xss.map((l, i) => (i === xss.length - 1 ? [...l, +v] : l));
      else if (a === 'new') xss = [...xss, []];
      else if (a === 'clear') xss = [];
      else guess = { ...guess, [v]: w === '1' };
    });
  });

  register('x3_2-adjunctions', root => {
    let from = 'K', to = 'E';
    const count = Object.fromEntries(L.ADJ.map(A => [A.id, Object.fromEntries(L.ADJ.map(B => [B.id, L.functors(A, B).length]))]));
    mount(root, () => {
      const A = by(L.ADJ, from), B = by(L.ADJ, to), os = L.options(A, B), n = count[from][to], clash = os.filter(o => !o.left.length);
      const set = xs => (xs.length ? xs.join(' or ') : 'nothing');
      const row = o => `<tr><td>${o.d}</td><td>${o.from.length ? `${o.forced.join(' and ')} <small>(from ${o.from.map(a => `L(${a})`).join(', ')})</small>` : 'no demand'}</td><td>${set(o.allowed)}</td><td class="${o.left.length ? (o.left.length === 1 ? 'hot' : '') : 'clash'}">${o.left.length ? set(o.left) : 'impossible'}</td></tr>`;
      const verdictText = !n ? `<b>No arrow.</b> At ${clash[0].d} the first condition demands the values ${clash[0].forced.join(', ')} all at once. The left adjoint of “${A.name}” has made these rolls equal, and the one of “${B.name}” keeps them apart.`
        : n === 1 ? '<b>Exactly one arrow.</b> Every value is forced, and the function that results respects the order.'
        : `<b>${n} arrows.</b> Coins that do not pay for another full pack are reached by no L, and R does not see them. So their values are partly free, as long as the order is respected.`;
      return `<h4>One monad, three adjunctions</h4>
<p>All three round rolls up to full packs of 4. Rolls go from 0 to 8, coins too. A cell says how many functors K go from the row to the column with K ∘ L = L′ and R′ ∘ K = R. Click a cell.</p>
<div class="table"><table class="grid-table"><tr><th>from \\ to</th>${L.ADJ.map(b => `<th scope="col" class="${b.id === to ? 'hot' : ''}">${b.name}</th>`).join('')}</tr>
${L.ADJ.map(a => `<tr><th scope="row" class="${a.id === from ? 'hot' : ''}">${a.name}</th>${L.ADJ.map(b => `<td><button style="width:auto;min-width:2.4rem;padding:0 .5rem" data-cell="${a.id},${b.id}" aria-pressed="${a.id === from && b.id === to}" aria-label="from ${a.name} to ${b.name}: ${count[a.id][b.id]}">${count[a.id][b.id]}</button></td>`).join('')}</tr>`).join('')}</table></div>
<div aria-live="polite"><p><b>From ${A.name}</b> (${A.about}) <b>to ${B.name}</b> (${B.about}).</p>
<div class="table"><table><tr><th>d</th><th>K ∘ L = L′ demands</th><th>R′ ∘ K = R allows</th><th>K(d)</th></tr>${os.map(row).join('')}</table></div>
<p>${verdictText}</p></div>
<p>Now read the table of counts. Which row contains only 1s? Which column?</p>`;
    }, d => { if (!d.cell) return false; [from, to] = d.cell.split(','); });
  });
})();
