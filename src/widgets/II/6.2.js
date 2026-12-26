// Lecture II 6.2: free/forgetful adjunctions, monads from adjunctions. Pure logic first, tested in test/II/6.2.test.mjs.
window.CatsLogicII6_2 = (() => {
  /* ---- Small monoids, elements numbered from 0 ---- */
  const M = (id, name, els, table) => ({ id, name, els, one: 0, mul: (x, y) => table[x][y] });
  const MONOIDS = [
    M('one', '{e}', ['e'], [[0]]),
    M('and', '(Bool, and)', ['true', 'false'], [[0, 1], [1, 1]]),
    M('c2', '({0, 1}, + mod 2)', ['0', '1'], [[0, 1], [1, 0]]),
    M('c3', '({0, 1, 2}, + mod 3)', ['0', '1', '2'], [[0, 1, 2], [1, 2, 0], [2, 0, 1]]),
    M('last', '({e, x, y}, last wins)', ['e', 'x', 'y'], [[0, 1, 2], [1, 1, 2], [2, 1, 2]]),
  ];
  const functions = (n, m) => (n === 0 ? [[]] : functions(n - 1, m).flatMap(f => Array.from({ length: m }, (_, i) => [...f, i])));
  // null if f is a homomorphism, otherwise the first broken equation
  const broken = (A, B, f) => {
    if (f[A.one] !== B.one) return { law: 'unit', got: f[A.one] };
    for (const [x] of A.els.entries()) for (const [y] of A.els.entries())
      if (f[A.mul(x, y)] !== B.mul(f[x], f[y])) return { law: 'mul', x, y, whole: f[A.mul(x, y)], parts: B.mul(f[x], f[y]) };
    return null;
  };
  const homs = (A, B) => functions(A.els.length, B.els.length).filter(f => !broken(A, B, f));
  const evalWord = (B, q, w) => [...w].reduce((r, c) => B.mul(r, q['ab'.indexOf(c)]), B.one);

  /* ---- Down and up again: functions on words over a, b ---- */
  const words = n => (n === 0 ? [''] : [...words(n - 1), ...words(n - 1).filter(w => w.length === n - 1).flatMap(w => [w + 'a', w + 'b'])]);
  const add = { name: '(ℕ, +)', one: 0, op: ' + ', mul: (x, y) => x + y }, or = { name: '(Bool, or)', one: false, op: ' or ', mul: (x, y) => x || y },
    mod2 = { name: '({0, 1}, + mod 2)', one: 0, op: ' + ', mul: (x, y) => (x + y) % 2 }, str = { name: 'words, joined', one: '', op: ' ++ ', mul: (x, y) => x + y };
  const FUNS = [
    { id: 'length', name: 'length', N: add, h: w => w.length },
    { id: 'bs', name: 'how many b', N: add, h: w => [...w].filter(c => c === 'b').length },
    { id: 'has', name: 'contains b?', N: or, h: w => w.includes('b') },
    { id: 'odd', name: 'length mod 2', N: mod2, h: w => w.length % 2 },
    { id: 'twice', name: 'write every letter twice', N: str, h: w => [...w].map(c => c + c).join('') },
    { id: 'plus', name: 'length + 1', N: add, h: w => w.length + 1 },
    { id: 'run', name: 'longest run of a', N: add, h: w => Math.max(...w.split('b').map(r => r.length)) },
    { id: 'start', name: 'starts with b?', N: or, h: w => w[0] === 'b' },
    { id: 'rev', name: 'reverse', N: str, h: w => [...w].reverse().join('') },
  ];
  const rebuild = (N, h) => w => [...w].map(c => h(c)).reduce(N.mul, N.one);
  const homFailure = ({ N, h }) => {
    if (h('') !== N.one) return { u: null };
    for (const u of words(2)) for (const v of words(2)) if (h(u + v) !== N.mul(h(u), h(v))) return { u, v };
    return null;
  };

  /* ---- The monad laws on values ---- */
  // Lists are arrays. For Option, a layer is [] (none) or [x] (some x), so that map is the same function.
  const flat = xss => xss.flatMap(x => x);
  const MONADS = [
    { id: 'list', name: 'lists, ε = multiply out', kind: 'list', mu: flat, holds: { outside: true, inside: true, square: true } },
    { id: 'first', name: 'lists, ε = keep only the first', kind: 'list', mu: x => x[0] ?? [], holds: { outside: true, inside: false, square: true } },
    { id: 'back', name: 'lists, ε = multiply from right to left', kind: 'list', mu: x => flat([...x].reverse()), holds: { outside: true, inside: false, square: false } },
    { id: 'opt', name: 'Option, ε = “or else the chosen point”', kind: 'opt', mu: flat, holds: { outside: true, inside: true, square: true } },
  ];
  const INPUTS = {
    list: { one: [[1, 2], [1, 2, 3], [7], []], three: [[[[1, 2], [3]], [[], [4]]], [[[1], [2]], [[3]]], [[], [[5]]], []] },
    opt: { one: [[1], []], three: [[[[1]]], [[[]]], [[]], []] },
  };
  const eta = x => [x];
  const routes = (m, law, x) => (law === 'outside' ? [[x, eta(x), m.mu(eta(x))], [x]]
    : law === 'inside' ? [[x, x.map(eta), m.mu(x.map(eta))], [x]]
    : [[x, m.mu(x), m.mu(m.mu(x))], [x, x.map(m.mu), m.mu(x.map(m.mu))]]);
  const same = (x, y) => JSON.stringify(x) === JSON.stringify(y);
  const show = (x, kind) => (typeof x === 'number' ? String(x) : kind === 'list' ? `[${x.map(y => show(y, kind)).join(', ')}]` : x.length ? `some ${Array.isArray(x[0]) && x[0].length ? `(${show(x[0], kind)})` : show(x[0], kind)}` : 'none');

  /* ---- State: S = {0, 1} ---- */
  const PROGS = [
    { id: 'stay', name: 'stay', run: s => ['x', s] },
    { id: 'flip', name: 'flip', run: s => ['y', 1 - s] },
    { id: 'reset', name: 'reset', run: () => ['z', 0] },
  ];
  const join = mm => s => { const [m, t] = mm[s]; return PROGS[m].run(t); };
  const wrong = mm => s => PROGS[mm[s][0]].run(s);
  return { MONOIDS, functions, broken, homs, evalWord, words, FUNS, rebuild, homFailure, MONADS, INPUTS, routes, same, show, PROGS, join, wrong };
})();

(() => {
  if (!window.CatsUI) return;
  const L = window.CatsLogicII6_2, { button, mount, verdict, register } = window.CatsUI;

  register('x6_2-count', root => {
    const S = ['and', 'c2', 'c3', 'last', 'free1', 'free2'], T = L.MONOIDS, by = id => T.find(m => m.id === id);
    const gens = s => (s === 'free1' ? ['a'] : ['a', 'b']), free = s => s.startsWith('free'), nameOf = s => (free(s) ? `F{${gens(s).join(', ')}}` : by(s).name);
    const cell = (s, N) => { const n = N.els.length; return free(s) ? [n ** gens(s).length, n ** gens(s).length] : [L.homs(by(s), N).length, n ** by(s).els.length]; };
    let s = 'c2', t = 2;
    mount(root, () => {
      const N = T[t], [h, f] = cell(s, N);
      const graph = (els, g) => els.map((e, i) => `${e} ↦ ${N.els[g[i]]}`).join(', ');
      let detail;
      if (free(s)) {
        const X = gens(s), sample = s === 'free1' ? ['aa', 'aaa'] : ['ab', 'ba', 'aba'];
        detail = `<p>Every function q from {${X.join(', ')}} to the elements of ${N.name} is the bottom half of exactly one homomorphism h. The two columns have the same length, whatever the monoid.</p>
<div class="table"><table><tr><th>q, downstairs</th><th>h, upstairs, on some words</th></tr>${L.functions(X.length, N.els.length).map(q => `<tr><td>${graph(X, q)}</td><td>${sample.map(w => `${w} ↦ ${N.els[L.evalWord(N, q, w)]}`).join(', ')}</td></tr>`).join('')}</table></div>`;
      } else {
        const A = by(s), all = L.functions(A.els.length, N.els.length).map(g => ({ g, b: L.broken(A, N, g) })), good = all.filter(x => !x.b), bad = all.filter(x => x.b);
        const why = ({ g, b }) => (b.law === 'unit' ? `the unit ${A.els[A.one]} goes to ${N.els[b.got]}, which is not the unit of the target` : `${A.els[b.x]} · ${A.els[b.y]} = ${A.els[A.mul(b.x, b.y)]} goes to ${N.els[b.whole]}, but ${N.els[g[b.x]]} · ${N.els[g[b.y]]} = ${N.els[b.parts]}`);
        detail = `<p>${bad.length ? `${good.length} of the ${all.length} functions ${good.length === 1 ? 'respects' : 'respect'} the structure. The source has equations, and each of the other ${bad.length} breaks one of them.` : 'Every function respects the structure here, because the target has only one element.'}</p>
<div class="table"><table>${good.map(x => `<tr><td>${graph(A.els, x.g)}</td><td><span class="ok">✓</span> homomorphism</td></tr>`).join('')}${bad.slice(0, 5).map(x => `<tr><td>${graph(A.els, x.g)}</td><td><span class="no">✗</span> ${why(x)}</td></tr>`).join('')}</table></div>${bad.length > 5 ? `<p>… and ${bad.length - 5} more functions that fail.</p>` : ''}`;
      }
      return `<h4>How many arrows, upstairs and downstairs?</h4>
<p>Each cell shows two numbers. First, the homomorphisms from the row to the column. Second, the functions: from <em>all elements</em> of the row, or in the last two rows from the <em>generators</em>. Click a cell.</p>
<div class="table"><table class="grid-table"><tr><th>from</th>${T.map((n, i) => `<th scope="col" class="${i === t ? 'hot' : ''}">to ${n.name}</th>`).join('')}</tr>
${S.map(r => `<tr><th scope="row" style="text-align:left" class="${r === s ? 'hot' : ''}">${nameOf(r)}</th>${T.map((n, i) => { const [x, y] = cell(r, n); return `<td><button style="width:auto;padding:0 .5rem" data-cell="${r},${i}" aria-pressed="${r === s && i === t}" aria-label="from ${nameOf(r)} to ${n.name}: ${x} homomorphisms, ${y} functions">${x}&nbsp;/&nbsp;${y}</button></td>`; }).join('')}</tr>`).join('')}</table></div>
<div aria-live="polite"><p><b>From ${nameOf(s)} to ${N.name}: ${h} ${h === 1 ? 'homomorphism' : 'homomorphisms'}, ${f} ${f === 1 ? 'function' : 'functions'}.</b></p>${detail}</div>`;
    }, d => { if (!d.cell) return false; const [r, i] = d.cell.split(','); s = r; t = +i; });
  });

  register('x6_2-roundtrip', root => {
    let id = 'length', word = 'ba';
    mount(root, () => {
      const f = L.FUNS.find(x => x.id === id), { N, h } = f, k = L.rebuild(N, h), all = L.words(3), diff = all.filter(w => h(w) !== k(w)), bad = L.homFailure(f);
      const v = x => (typeof x === 'string' ? x || 'the empty word' : String(x)), w = x => x || '(empty)', letters = [...word];
      const law = bad && (bad.u === null ? `it sends the empty word to ${v(h(''))}, and the unit of ${N.name} is ${v(N.one)}` : `h(${bad.u}) and h(${bad.v}) are ${v(h(bad.u))} and ${v(h(bad.v))}, which combine to ${v(N.mul(h(bad.u), h(bad.v)))}, but h(${bad.u + bad.v}) is ${v(h(bad.u + bad.v))}`);
      return `<h4>Down and up again</h4>
<p>Choose a function h on words over a and b. We keep only its values on the one-letter words, and rebuild a homomorphism from these two values. Do we get h back?</p>
<div class="bar">${L.FUNS.map(x => button(x.name, x.id === id, `data-act="fun:${x.id}"`)).join('')}</div>
<p><b>Down:</b> q(a) = h([a]) = <b>${v(h('a'))}</b> and q(b) = h([b]) = <b>${v(h('b'))}</b>, two elements of ${N.name}.</p>
<p><b>Up:</b> all words with at most three letters. Click one to see how its new value is computed.</p>
<div class="bar">${all.map(x => `<button data-act="word:${x}" aria-pressed="${x === word}"${h(x) === k(x) ? '' : ' style="border-color:var(--bad)"'}>${w(x)}</button>`).join('')}</div>
<div aria-live="polite"><div class="table"><table><tr><th>Station</th><th>Value for ${w(word)}</th></tr>
<tr><td>the list</td><td>[${letters.join(', ')}]</td></tr>
<tr><td>F q: apply q to each entry</td><td>[${letters.map(c => v(h(c))).join(', ')}]</td></tr>
<tr><td>ε: multiply out in ${N.name}</td><td>${letters.length ? `${letters.map(c => v(h(c))).join(N.op)}${letters.length > 1 ? ` = ${v(k(word))}` : ''}` : `the unit, ${v(N.one)}`}</td></tr>
<tr><td>compare: h itself</td><td class="${h(word) === k(word) ? '' : 'clash'}">${v(h(word))}</td></tr></table></div>
<ul class="checks"><li>${bad ? verdict(false, `h is <b>not a homomorphism</b>: ${law}. So h is only a function, an arrow of <b>Set</b> between the underlying sets. It is not an arrow of <b>Mon</b>.`) : verdict(true, 'h is a homomorphism, so it is an arrow of <b>Mon</b>.')}</li>
<li>${diff.length ? verdict(false, `The rebuilt function differs from h on ${diff.length} of these 15 words (red borders), for example on ${w(diff[0])}: h gives ${v(h(diff[0]))}, the rebuilt one ${v(k(diff[0]))}. What comes up is always a homomorphism, so it cannot be h.`) : verdict(true, 'The rebuilt function agrees with h on all 15 words. The two values q(a) and q(b) contain everything there is to know about h.')}</li></ul></div>`;
    }, d => {
      const i = d.act?.indexOf(':'); if (!(i > 0)) return false;
      if (d.act.startsWith('fun:')) id = d.act.slice(i + 1); else word = d.act.slice(i + 1);
    });
  });

  register('x6_2-laws', root => {
    let mi = 0, law = 'outside', k = 0;
    const LAWS = { outside: 'wrap outside, flatten', inside: 'wrap inside, flatten', square: 'three layers, two routes' };
    const STEPS = { outside: [['start', 'wrap the whole: η at T X', 'flatten: μ'], ['nothing to do']], inside: [['start', 'wrap each entry: T η', 'flatten: μ'], ['nothing to do']], square: [['start', 'outer two layers first: μ at T X', 'flatten: μ'], ['start', 'inner two layers first: T μ', 'flatten: μ']] };
    const REASON = {
      outside: 'This law is the triangle identity “wrap one element, then evaluate”, for the monoid or pointed set that is F X itself.',
      inside: 'This law is the other triangle identity, “wrap every generator, then evaluate”, moved downstairs by U.',
      square: 'This law is naturality of ε: it does not matter whether we evaluate inside first or outside first, because evaluating is itself an arrow upstairs, and ε respects all of those.',
    };
    const BLAME = {
      first: { outside: 'Holds, but only by luck: a list with one entry is multiplied out correctly by its first entry.', inside: '“Wrap every generator, then evaluate” should be the identity, and this ε forgets all entries but the first.', square: 'Holds here: the first of the first is the same on both routes. A law may survive even if ε is not an arrow upstairs.' },
      back: { outside: 'Holds, but only by luck: with one entry, there is no order to get wrong.', inside: '“Wrap every generator, then evaluate” should be the identity, and this ε turns the list round.', square: 'This ε is not a homomorphism, so it is no arrow upstairs, and nothing promises that two of them may change places. One route turns the parts round, the other turns the entries of each part round as well.' },
    };
    mount(root, () => {
      const m = L.MONADS[mi], xs = L.INPUTS[m.kind][law === 'square' ? 'three' : 'one'], x = xs[k], rs = L.routes(m, law, x), ends = rs.map(r => r.at(-1)), ok = L.same(...ends), s = y => L.show(y, m.kind);
      const col = (r, i) => `<div><b>${rs.length === 2 && law === 'square' ? `Route ${i + 1}` : i ? 'The other side' : 'One side'}</b><div class="table"><table>${r.map((y, j) => `<tr><td>${STEPS[law][i][j]}</td><td class="${j === r.length - 1 ? (ok ? 'hot' : 'clash') : ''}">${s(y)}</td></tr>`).join('')}</table></div></div>`;
      const good = m.holds[law];
      return `<h4>From the adjunction to the monad laws</h4>
<p>Flattening is μ = U ε F: evaluate, in the free object. Choose an ε, a law and a value. Two of the four are sabotaged.</p>
<div class="bar">${L.MONADS.map((n, i) => button(n.name, i === mi, `data-act="m:${i}"`)).join('')}</div>
<div class="bar">${Object.entries(LAWS).map(([i, n]) => button(n, i === law, `data-act="l:${i}"`)).join('')}</div>
<div class="bar"><span>Value:</span>${xs.map((y, i) => button(s(y), i === k, `data-act="x:${i}"`)).join('')}</div>
<div aria-live="polite"><div class="cols" style="grid-template-columns:repeat(auto-fit,minmax(15rem,1fr))">${rs.map(col).join('')}</div>
<ul class="checks"><li>${ok ? verdict(true, `Both end at ${s(ends[0])}.${good ? '' : ' <b>This value does not show the problem.</b> Try another one.'}`) : verdict(false, `They end at ${s(ends[0])} and ${s(ends[1])}. One such value is enough: the law fails.`)}</li>
<li>${good ? verdict(true, `The law holds for every value. ${BLAME[m.id]?.[law] ?? REASON[law]}`) : verdict(false, `The law fails for this ε. ${BLAME[m.id][law]}`)}</li></ul></div>`;
    }, d => {
      const [a, v] = d.act.split(':');
      if (a === 'm') { if (L.MONADS[+v].kind !== L.MONADS[mi].kind) k = 0; mi = +v; }
      else if (a === 'l') { if ((v === 'square') !== (law === 'square')) k = 0; law = v; }
      else k = +v;
    });
  });

  register('x6_2-state', root => {
    let mm = [[1, 1], [2, 0]];
    mount(root, () => {
      const r = L.join(mm), w = L.wrong(mm), pair = ([v, s]) => `(${v}, ${s})`, diff = [0, 1].filter(s => pair(r(s)) !== pair(w(s)));
      const luck = [0, 1].map(s => (mm[s][1] === s ? `from ${s}, the outer program leaves the state as it was` : `from ${s}, the state does change, but <i>reset</i> does not look at it`)).join('; ');
      return `<h4>Where does the state go?</h4>
<p>A value of T (T A) for S = {0, 1}: for each start state, choose what the outer program returns (an inner program) and which state it leaves behind.</p>
<div class="table"><table><tr><th>Inner program</th><th>from 0</th><th>from 1</th></tr>${L.PROGS.map(p => `<tr><th scope="row">${p.name}</th><td>${pair(p.run(0))}</td><td>${pair(p.run(1))}</td></tr>`).join('')}</table></div>
${[0, 1].map(s => `<div class="bar"><span>From ${s}, return</span>${L.PROGS.map((p, i) => button(p.name, mm[s][0] === i, `data-act="p:${s}:${i}"`)).join('')}<span>and leave state</span>${[0, 1].map(t => button(t, mm[s][1] === t, `data-act="s:${s}:${t}" aria-label="from ${s}, leave state ${t}"`)).join('')}</div>`).join('')}
<div aria-live="polite"><div class="table"><table><tr><th>Start</th><th>outer program gives</th><th>ε applies the first to the second</th><th>mistake: use the start state</th></tr>
${[0, 1].map(s => { const [m, t] = mm[s], n = L.PROGS[m].name; return `<tr><td>${s}</td><td>(${n}, ${t})</td><td class="hot">${n}(${t}) = <b>${pair(r(s))}</b></td><td class="${diff.includes(s) ? 'clash' : ''}">${n}(${s}) = ${pair(w(s))}</td></tr>`; }).join('')}</table></div>
<p>${diff.length ? `<b>The mistake shows</b> at start ${diff.join(' and ')}. But look at the middle columns: ε receives the pair (program, new state) and nothing else. The start state is not in the pair, so ε <em>cannot</em> use it.` : `On this choice the mistake would go unnoticed: ${luck}. Change something to make the last column differ.`}</p></div>`;
    }, d => { const [a, s, v] = d.act.split(':'); mm = mm.map((x, i) => (i !== +s ? x : a === 'p' ? [+v, x[1]] : [x[0], +v])); });
  });
})();
