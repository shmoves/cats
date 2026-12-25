// Lecture II 3.2: free monoids. The logic is pure and tested in test/II/3.2.test.mjs.
window.CatsLogicII3_2 = (() => {
  /* ---- Expressions and laws ---- */
  // An expression is a string ('e', 'a', 'b') or a pair [left, right].
  const LEAVES = ['e', 'a', 'b'];
  const shapes = n => (n === 1 ? LEAVES : Array.from({ length: n - 1 }, (_, i) => i + 1).flatMap(k => shapes(k).flatMap(l => shapes(n - k).map(r => [l, r]))));
  const EXPRS = [1, 2, 3].flatMap(shapes);
  const show = (t, top = true) => (typeof t === 'string' ? t : top ? `${show(t[0], false)}·${show(t[1], false)}` : `(${show(t, true)})`);
  const flat = t => (typeof t === 'string' ? [t] : [...flat(t[0]), ...flat(t[1])]);
  const dropUnits = t => {
    if (typeof t === 'string') return t;
    const l = dropUnits(t[0]), r = dropUnits(t[1]);
    return l === 'e' ? r : r === 'e' ? l : [l, r];
  };
  // laws: {unit, assoc, comm, idem, glue}. The last three only make sense on words, so they need the first two.
  const normal = (t, laws) => {
    if (laws.unit) t = dropUnits(t);
    if (!laws.assoc) return show(t);
    let w = flat(t);
    if (laws.unit) {
      w = w.filter(c => c !== 'e');
      if (laws.glue) w = w.map(() => 'a');
      if (laws.comm) w = [...w].sort();
      if (laws.idem) w = w.filter((c, i) => c !== w[i - 1]);
    }
    return w.join('') || 'e';
  };
  const classes = laws => {
    const m = new Map();
    for (const t of EXPRS) { const k = normal(t, laws); m.set(k, [...(m.get(k) ?? []), t]); }
    return [...m].map(([name, members]) => ({ name, members }));
  };

  /* ---- Monoids and folds ---- */
  const MONOIDS = [
    { id: 'add', name: '(ℕ, +)', op: ' + ', one: 0, mul: (x, y) => x + y, opts: [0, 1, 2, 3], start: [2, 3], misses: q => (q.includes(1) ? null : 1) },
    { id: 'mul', name: '(ℕ, ×)', op: ' × ', one: 1, mul: (x, y) => x * y, opts: [0, 1, 2, 3], start: [2, 3], misses: () => 5 },
    { id: 'and', name: '(Bool, and)', op: ' ∧ ', one: true, mul: (x, y) => x && y, opts: [true, false], start: [true, false], all: [true, false] },
    { id: 'clock', name: '({0, 1, 2}, + modulo 3)', op: ' + ', one: 0, mul: (x, y) => (x + y) % 3, opts: [0, 1, 2], start: [1, 2], all: [0, 1, 2] },
    { id: 'last', name: '({e, x, y}, the last one wins)', op: ' · ', one: 'e', mul: (x, y) => (y === 'e' ? x : y), opts: ['e', 'x', 'y'], start: ['x', 'y'], all: ['e', 'x', 'y'] },
    { id: 'str', name: '(strings over x, y; joining)', op: ' ++ ', one: '', mul: (x, y) => x + y, opts: ['', 'x', 'y', 'xy'], start: ['x', 'xy'], misses: q => ['x', 'y'].find(c => !q.includes(c)) ?? null },
  ];
  const fold = (M, q, w) => [...w].reduceRight((r, c) => M.mul(q[c === 'a' ? 0 : 1], r), M.one);
  const words = n => (n === 0 ? [''] : [...words(n - 1), ...words(n - 1).filter(w => w.length === n - 1).flatMap(w => [w + 'a', w + 'b'])]);
  const generated = (M, q) => {
    const seen = [M.one];
    for (let i = 0; i < seen.length; i++) for (const g of q) { const v = M.mul(seen[i], g); if (!seen.includes(v)) seen.push(v); }
    return seen;
  };
  const missed = (M, q) => (M.all ? M.all.find(v => !generated(M, q).includes(v)) ?? null : M.misses(q));
  const fibres = (M, q, n = 3) => {
    const m = new Map();
    for (const w of words(n)) { const v = fold(M, q, w); m.set(v, [...(m.get(v) ?? []), w]); }
    return [...m].map(([value, ws]) => ({ value, words: ws }));
  };
  // Two words generate freely exactly when they do not commute. In the other monoids here, h always glues.
  const injective = (M, q) => M.id === 'str' && q[0] + q[1] !== q[1] + q[0];

  /* ---- Candidates for "a monoid with generators a and b" ---- */
  const CANDS = [
    { key: 'A', name: 'words over {a, b}', p: ['a', 'b'] },
    { key: 'B', name: 'words over {a, b, c}', p: ['a', 'b'] },
    { key: 'C', name: 'pairs of numbers, added', p: ['(1, 0)', '(0, 1)'] },
    { key: 'D', name: '(ℕ, +)', p: ['1', '1'] },
    { key: 'E', name: 'only one element, e', p: ['e', 'e'] },
    { key: 'F', name: 'words over {a, b}', p: ['aa', 'b'] },
  ];
  const HOMS = ['111111', '∞∞∞∞1∞', '001110', '000110', '000010', '000011'].map(r => [...r]);
  const reason = (i, j) => {
    const M = CANDS[i], N = CANDS[j], [qa, qb] = N.p;
    switch (M.key) {
      case 'A': return `<b>Exactly one.</b> Replace each letter: a by ${qa} and b by ${qb}. So h(ab) has to be the product of ${qa} and ${qb}, and every other word is settled in the same way.`;
      case 'B': return N.key === 'E'
        ? '<b>Exactly one</b>, but only because N has a single element. There is no choice for h(c) here. In every other column there is.'
        : `<b>Infinitely many.</b> The triangle settles h(a) = ${qa} and h(b) = ${qb}. Nothing settles h(c): any element of N will do. The letter c is <em>junk</em>, an element that does not come from the generators.`;
      case 'C': return HOMS[i][j] === '1'
        ? `<b>Exactly one:</b> h(m, n) is ${qa} taken m times, combined with ${qb} taken n times. It works because in this N the order does not matter.`
        : `<b>None.</b> In M we have (1, 0) + (0, 1) = (0, 1) + (1, 0). So h would have to give the same for both orders. But in N, ${qa} followed by ${qb} is not ${qb} followed by ${qa}. The equation ab = ba holds in M and not in N.`;
      case 'D': return HOMS[i][j] === '1'
        ? '<b>Exactly one.</b> In this N the two generators are the same element as well, so nothing is asked of h that it cannot do.'
        : `<b>None.</b> In M both generators are the number 1. So h(1) would have to be ${qa} and ${qb} at the same time.`;
      case 'E': return N.key === 'E'
        ? '<b>Exactly one</b>, the identity.'
        : `<b>None.</b> h must send the unit e to the unit of N. But the generator a also is e in M, and it must go to ${qa}, which is not the unit of N.`;
      default: return N.key === 'F'
        ? '<b>Exactly one</b>, the identity. The triangle asks for h(aa) = aa, so h(a) · h(a) = aa, and only h(a) = a does that.'
        : N.key === 'E' ? '<b>Exactly one</b>, because N has only one element.'
        : `<b>None.</b> The generator is aa here, so the triangle asks for h(a) · h(a) = ${qa}. No element of N gives ${qa} when combined with itself. The word a is <em>junk</em> in M, and here it even stands in the way.`;
    }
  };
  return { EXPRS, show, normal, classes, MONOIDS, fold, words, generated, missed, fibres, injective, CANDS, HOMS, reason };
})();

(() => {
  if (!window.CatsUI) return;
  const L = window.CatsLogicII3_2, { button, mount, verdict, register } = window.CatsUI;

  register('x3_2-laws', root => {
    let laws = { unit: false, assoc: false, comm: false, idem: false, glue: false }, pick = null;
    const names = { unit: 'unit laws', assoc: 'associativity', comm: 'ab = ba', idem: 'aa = a, bb = b', glue: 'a = b' };
    const about = () => {
      const { unit, assoc, comm, idem, glue } = laws;
      if (!unit && !assoc) return 'No laws at all. Every expression is its own element, brackets and all. e is only a third letter.';
      if (!assoc) return 'Now e disappears wherever it stands. But (a·a)·b and a·(a·b) are still two things, so this is not a monoid.';
      if (!unit) return 'Now brackets do not matter. But e·a and a are still two things, so this is not a monoid.';
      if (!comm && !idem && !glue) return '<b>This is the free monoid on a and b</b>, as far as three letters reach: the empty word, 2 words with one letter, 4 with two and 8 with three. Two expressions are together only if the laws put them together.';
      const what = glue ? (idem ? 'Only two elements are left: e, and “something”. This is “or” on Bool, with a = b = true.' : 'Only the number of letters is left. This is (ℕ, +), with a = b = 1.')
        : comm && idem ? 'All that is left is which letters occur: nothing, a, b, or both. This is union of subsets of {a, b}.'
        : comm ? 'Order is lost, and the two counts are left. These are pairs of numbers, added entry by entry.' : 'Repetitions in a row are lost, and order is kept.';
      return `<b>Still a monoid, but no longer free on a and b</b>, because somebody added ${[comm, idem, glue].filter(Boolean).length > 1 ? 'equations' : 'an equation'} that no law asks for. ${what}${glue && comm ? ' (Here ab = ba adds nothing new: it follows from a = b.)' : ''}`;
    };
    mount(root, () => {
      const cs = L.classes(laws), free = laws.unit && laws.assoc, extra = laws.comm || laws.idem || laws.glue;
      const sel = cs.find(c => c.name === pick);
      let detail = '<p>Pick an element to see which expressions stand for it.</p>';
      if (sel) {
        const n = sel.members.length, group = new Map();
        for (const t of sel.members) { const k = L.normal(t, { unit: laws.unit, assoc: laws.assoc }); group.set(k, [...(group.get(k) ?? []), L.show(t)]); }
        detail = `<p><b>${sel.name}</b> stands for ${n} ${n === 1 ? 'expression' : 'expressions'}.${extra && group.size > 1 ? ` The laws alone make ${group.size} different elements of them, one in each row. The rows were put together by the extra equation.` : n > 1 ? ' The laws you switched on make them equal.' : ''}</p>
<div class="table"><table>${[...group].map(([k, ts]) => `<tr>${extra ? `<th scope="row">${k}</th>` : ''}<td>${ts.join(', &nbsp;')}</td></tr>`).join('')}</table></div>`;
      }
      const law = k => button(names[k], laws[k], `data-act="law:${k}"${!free && !['unit', 'assoc'].includes(k) ? ' disabled style="opacity:.5"' : ''}`);
      return `<h4>What is forced, and what is an accident?</h4>
<p>Take all ${L.EXPRS.length} expressions with at most three letters from e, a, b. Switch on equations, and watch how many different elements are left.</p>
<div class="bar"><span>The laws of a monoid:</span>${law('unit')}${law('assoc')}</div>
<div class="bar"><span>Extra equations${free ? '' : ' (first switch on both laws)'}:</span>${law('comm')}${law('idem')}${law('glue')}</div>
<div aria-live="polite"><p><b>${cs.length} different elements.</b> ${about()}</p></div>
<div class="bar">${cs.map(c => button(`${c.name}${c.members.length > 1 ? ` <small>×${c.members.length}</small>` : ''}`, c.name === pick, `data-act="see:${c.name}"`)).join('')}</div>
<div aria-live="polite">${detail}</div>`;
    }, d => {
      const [k, v] = d.act.split(':');
      if (k === 'see') { pick = pick === v ? null : v; return; }
      laws = { ...laws, [v]: !laws[v] };
      if (!laws.unit || !laws.assoc) laws.comm = laws.idem = laws.glue = false;
      pick = null;
    });
  });

  register('x3_2-rank', root => {
    let at = [0, 0];
    mount(root, () => {
      const [i, j] = at, C = L.CANDS, row = L.HOMS[i], M = C[i], N = C[j];
      const none = C.filter((_, k) => row[k] === '0').map(c => c.key), many = C.filter((_, k) => row[k] === '∞').map(c => c.key);
      const sum = !none.length && !many.length ? verdict(true, `Row ${M.key} has a 1 in every column. It passes this test against all six candidates. That it passes against <em>every</em> monoid takes a proof, which follows below.`)
        : verdict(false, `Row ${M.key} is not the best candidate. ${none.length ? `No homomorphism to ${none.join(', ')}: M has an equation, or an element, that they cannot follow.` : ''} ${many.length ? `Several homomorphisms to ${many.join(', ')}: something in M is not settled by the generators.` : ''}`);
      return `<h4>Which candidate is the best?</h4>
<p>Six monoids, each with two chosen elements p(a) and p(b). A cell counts the homomorphisms h from the row monoid M to the column monoid N that send generators to generators. Click a cell to see why.</p>
<div class="table"><table class="grid-table"><tr><th>M</th><th>p(a), p(b)</th>${C.map((c, k) => `<th scope="col" class="${k === j ? 'hot' : ''}">to ${c.key}</th>`).join('')}</tr>
${C.map((c, r) => `<tr><th scope="row" style="text-align:left" class="${r === i ? 'hot' : ''}">${c.key}: ${c.name}</th><td>${c.p.join(', ')}</td>${C.map((_, k) => `<td>${button(L.HOMS[r][k], r === i && k === j, `data-cell="${r},${k}" aria-label="from ${c.key} to ${C[k].key}: ${{ 0: 'none', 1: 'exactly one', '∞': 'infinitely many' }[L.HOMS[r][k]]}"`)}</td>`).join('')}</tr>`).join('')}</table></div>
<div aria-live="polite"><p>From <b>${M.key}</b> (${M.name}; ${M.p.join(', ')}) to <b>${N.key}</b> (${N.name}; ${N.p.join(', ')}). ${L.reason(i, j)}</p>
<ul class="checks"><li>${sum}</li></ul></div>`;
    }, d => { if (!d.cell) return false; at = d.cell.split(',').map(Number); });
  });

  register('x3_2-fold', root => {
    let k = 0, q = [...L.MONOIDS[0].start], word = 'abba', cut = 2;
    const draw = mount(root, () => {
      const M = L.MONOIDS[k], v = x => (x === '' ? '“”' : typeof x === 'string' && M.id === 'str' ? `“${x}”` : String(x)), w = x => x || 'the empty word';
      const val = L.fold(M, q, word), u = word.slice(0, cut), t = word.slice(cut), hu = L.fold(M, q, u), ht = L.fold(M, q, t);
      const steps = word ? `${[...word].map(c => `q(${c})`).join(' · ')} = ${[...word].map(c => v(q[c === 'a' ? 0 : 1])).join(M.op)} = ` : 'the unit = ';
      const fib = L.fibres(M, q), glued = fib.filter(f => f.words.length > 1), miss = L.missed(M, q), inj = L.injective(M, q);
      const pickq = (n, c) => `<label>q(${c}) = <select data-q="${n}">${M.opts.map((o, i) => `<option value="${i}"${o === q[n] ? ' selected' : ''}>${v(o)}</option>`).join('')}</select></label>`;
      return `<h4>You choose two values, h does the rest</h4>
<p>Choose a monoid N and any two elements q(a), q(b) in it. Then build a word. The homomorphism h has no choice left.</p>
<div class="bar"><label>N = <select data-n="1">${L.MONOIDS.map((m, i) => `<option value="${i}"${i === k ? ' selected' : ''}>${m.name}</option>`).join('')}</select></label>${pickq(0, 'a')}${pickq(1, 'b')}</div>
<div class="bar"><span>Word:</span>${button('add a', null, `data-act="a"${word.length > 7 ? ' disabled' : ''}`)}${button('add b', null, `data-act="b"${word.length > 7 ? ' disabled' : ''}`)}${button('remove last', null, `data-act="del"${word ? '' : ' disabled'}`)}${button('clear', null, `data-act="clear"${word ? '' : ' disabled'}`)}</div>
<div aria-live="polite"><p><b>h(${w(word)})</b> = ${steps}<b>${v(val)}</b></p>
<p>Cut the word in two: ${button('←', null, `data-act="left" aria-label="move the cut to the left"${cut ? '' : ' disabled'}`)} <b>${u || '(empty)'} | ${t || '(empty)'}</b> ${button('→', null, `data-act="right" aria-label="move the cut to the right"${cut < word.length ? '' : ' disabled'}`)} Then h(${u || 'empty'}) · h(${t || 'empty'}) = ${v(hu)}${M.op}${v(ht)} = <b>${v(M.mul(hu, ht))}</b>, the same as before.</p></div>
<h4>What h glues, and what it misses</h4>
<p>All 15 words with at most three letters, sorted by their value. Words in one row are glued together by h.</p>
<div class="table"><table><tr><th>Value in N</th><th>Words</th></tr>${fib.map(f => `<tr><td>${v(f.value)}</td><td class="${f.words.length > 1 ? 'hot' : ''}">${f.words.map(x => x || '(empty)').join(', ')}</td></tr>`).join('')}</table></div>
<ul class="checks" aria-live="polite"><li>${inj ? verdict(true, 'h glues nothing, for words of any length. So h puts a copy of the free monoid inside N.') : verdict(false, `h glues: for example ${glued[0].words.slice(0, 2).map(w).join(' and ')} get the same value ${v(glued[0].value)}. In N an equation holds between them that the laws do not force.`)}</li>
<li>${miss === null ? verdict(true, `h misses nothing. ${inj ? 'So N is the free monoid once more, with new names for the letters.' : 'So N is the free monoid with some words glued together.'}`) : verdict(false, `h misses ${v(miss)}, for example. That element of N cannot be reached from q(a) and q(b).`)}</li></ul>`;
    }, d => {
      if (d.act === 'a' || d.act === 'b') { if (cut === word.length) cut++; word += d.act; }
      else if (d.act === 'del') { word = word.slice(0, -1); cut = Math.min(cut, word.length); }
      else if (d.act === 'clear') { word = ''; cut = 0; }
      else if (d.act === 'left') cut = Math.max(0, cut - 1);
      else if (d.act === 'right') cut = Math.min(word.length, cut + 1);
      else return false;
    });
    root.addEventListener('change', e => {
      const s = e.target.dataset;
      if (s.n) { k = +e.target.value; q = [...L.MONOIDS[k].start]; draw(); }
      else if (s.q) { q[+s.q] = L.MONOIDS[k].opts[+e.target.value]; draw(); }
    });
  });
})();
