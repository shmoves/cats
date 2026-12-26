// Interactive parts of lecture III 3.1. CatsLogicIII3_1 is pure and tested in test/III/3.1.test.mjs.
window.CatsLogicIII3_1 = (() => {
  const same = (a, b) => JSON.stringify(a) === JSON.stringify(b);
  const show = v => (Array.isArray(v) ? `[${v.map(show).join(', ')}]` : String(v));

  /* ----- Families on lists of whole numbers, and partners ----- */
  const FAMS = [
    { id: 'rev', name: 'reverse', run: xs => [...xs].reverse(), natural: true, why: 'It moves the entries by their places and never looks at them. So it is natural, and every partner is a good one.' },
    { id: 'ev', name: 'keep if the length is even', run: xs => (xs.length % 2 ? [] : xs), natural: true, why: 'It looks at the length only, and no h changes the length. So it is natural.' },
    { id: 'sort', name: 'sort', run: xs => [...xs].sort((a, b) => a - b), natural: false, why: 'It compares entries. Its good partners are the functions that respect the order.' },
    { id: 'nodup', name: 'drop repeated entries', run: xs => xs.filter((x, i) => xs.indexOf(x) === i), natural: false, why: 'It asks whether two entries are equal. Its good partners are the functions that never make different numbers equal.' },
    { id: 'small', name: 'keep entries below 5', run: xs => xs.filter(x => x < 5), natural: false, why: 'It asks for the size of each entry. A good partner must keep small numbers below 5 and all others not below 5. None of these five functions does.' },
  ];
  const HS = [
    { id: 'inc', name: 'n + 1', run: n => n + 1 }, { id: 'dbl', name: '2 · n', run: n => 2 * n }, { id: 'neg', name: '10 − n', run: n => 10 - n },
    { id: 'mod', name: 'n mod 3', run: n => ((n % 3) + 3) % 3 }, { id: 'five', name: 'always 5', run: () => 5 },
  ];
  const LISTS = [[3, 1, 2], [1, 4, 1], [2, 7], [8], []];
  const routes = (f, h, xs) => ({ mapped: xs.map(h.run), hFirst: f.run(xs.map(h.run)), done: f.run(xs), fFirst: f.run(xs).map(h.run) });
  const agree = (f, h, xs) => { const r = routes(f, h, xs); return same(r.hFirst, r.fFirst); };
  const POOL = [...LISTS, ...Array.from({ length: 10 }, (_, a) => Array.from({ length: 10 }, (_, b) => [a, b])).flat()];
  const breaker = (f, h) => POOL.find(xs => !agree(f, h, xs)) ?? null;

  /* ----- Scanning a snake ----- */
  // Values: a number, an array, 'none', { some }, { pair: [x, y] }, or a function { text, fn } of the state s.
  const text = v => (typeof v === 'object' && !Array.isArray(v) && v !== null
    ? 'some' in v ? `some ${'some' in Object(v.some) ? `(${text(v.some)})` : text(v.some)}` : v.pair ? `(${v.pair.map(text).join(', ')})` : v.text
    : Array.isArray(v) ? `[${v.map(text).join(', ')}]` : String(v));
  const copies = n => x => Array(n).fill(x), opt = d => m => (m === 'none' ? d : m.some);
  const times10 = { text: 's ↦ 10 · s', fn: s => 10 * s }, plus1 = { text: 's ↦ s + 1', fn: s => s + 1 };
  const ADJ = [
    { id: 'free', name: 'free monoid', cups: [
      { name: 'x ↦ [x]', good: true, run: copies(1) },
      { name: 'x ↦ [x, x]', run: copies(2), fail: { R: 'The number has been counted twice.', L: 'Every entry has been doubled.' } },
      { name: 'x ↦ [ ]', run: copies(0), fail: { R: 'The number is gone, and the empty sum is 0.', L: 'The entries are gone, and joining empty lists gives the empty list.' } }],
      R: { at: 'the numbers with +', starts: [7, 3, 0], cup: 'the cup is taken at the whole value', cap: 'add up the list', up: (c, v) => c(v), down: v => v.reduce((a, b) => a + b, 0) },
      L: { at: 'the set of numbers', starts: [[1, 2], [5], []], cup: 'the cup works on every entry', cap: 'join the rows', up: (c, v) => v.map(c), down: v => v.flat() } },
    { id: 'def', name: 'add a default', cups: [
      { name: 'x ↦ some x', good: true, run: x => ({ some: x }) },
      { name: 'x ↦ none', run: () => 'none', fail: { R: 'The number is gone, and the default 0 stands in for it.', L: 'The value inside was replaced by none.' } }],
      R: { at: 'the numbers with default 0', starts: [7, 3, 0], cup: 'the cup is taken at the whole value', cap: 'unwrap, and answer 0 for none', up: (c, v) => c(v), down: opt(0) },
      L: { at: 'the set of numbers', starts: [{ some: 3 }, 'none'], cup: 'the cup works inside, if there is a value', cap: 'remove the outer layer; none stays none', up: (c, v) => (v === 'none' ? v : { some: c(v.some) }), down: opt('none') } },
    { id: 'cur', name: 'currying', cups: [
      { name: 'a ↦ (s ↦ (a, s))', good: true, run: a => ({ text: `s ↦ (${text(a)}, s)`, fn: s => ({ pair: [a, s] }) }) },
      { name: 'a ↦ (s ↦ (a, 0))', run: a => ({ text: `s ↦ (${text(a)}, 0)`, fn: () => ({ pair: [a, 0] }) }), fail: { R: 'The function is now always called with 0.', L: 'The state was replaced by 0.' } }],
      R: { at: 'the numbers; the state s is a number', starts: [times10, plus1], cup: 'pair the function with a state', cap: 'call the function with the state beside it', up: (c, v) => (v = { ...v, text: `u` }, c(v)), down: null },
      L: { at: 'the numbers; the state s is a number', starts: [{ pair: [3, 7] }, { pair: [4, 0] }], cup: 'the cup works on the first part', cap: 'call the function with the state beside it', up: (c, v) => ({ pair: [c(v.pair[0]), v.pair[1]] }), down: v => v.pair[0].fn(v.pair[1]) } },
  ];
  // The three values of a scan: bottom, between cup and cap, top.
  function scan(adj, snake, cup, start) {
    const A = ADJ.find(a => a.id === adj), S = A[snake], c = A.cups[cup], v = S.starts[start], mid = S.up(c.run, v);
    if (adj === 'cur' && snake === 'R') {
      const fn = s => { const [u, t] = mid.fn(s).pair; return u.fn(t); };
      return { vals: [v, mid, { text: c.good ? v.text : `s ↦ ${v.fn(0)}`, fn }], straight: [0, 1, 7].every(s => fn(s) === v.fn(s)) };
    }
    const end = S.down(mid);
    return { vals: [v, mid, end], straight: same(v, end) };
  }
  const FUN = 'functor L : C -> D\nfunctor R : D -> C\n';
  const SNAKES = {
    R: { pic: `${FUN}cuts\nstart R\n[η: -> R L] R\nR [ε: L R -> ]`, cuts: ['R', 'R L R', 'R'], layers: ['η ⋆ R', 'R ⋆ ε'] },
    L: { pic: `${FUN}cuts\nstart L\nL [η: -> R L]\n[ε: L R -> ] L`, cuts: ['L', 'L R L', 'L'], layers: ['L ⋆ η', 'ε ⋆ L'] },
  };

  /* ----- Pictures of cups and caps: one dot on every level ----- */
  // A cup [ '∪', p ] puts R L before the string p. A cap [ '∩', p ] closes the strings p and p + 1.
  const step = (w, [k, p]) => (k === '∪' ? w.slice(0, p) + 'RL' + w.slice(p) : w.slice(0, p) + w.slice(p + 2));
  const words = (start, dots) => dots.reduce((ws, d) => [...ws, step(ws.at(-1), d)], [start]);
  // Area to the left of place p: walk in from the right.
  const areas = (w, right) => { const out = [right]; for (const c of [...w].reverse()) out.unshift(c === 'L' ? 'D' : 'C'); return out; };
  const STARTS = [{ word: 'L', right: 'C' }, { word: 'R', right: 'D' }, { word: 'RL', right: 'C' }, { word: 'LR', right: 'D' }, { word: '', right: 'C' }];
  const cupPlaces = (w, right) => areas(w, right).map((a, i) => [a, i]).filter(x => x[0] === 'C').map(x => x[1]);
  const capPlaces = w => [...w].map((_, i) => i).filter(i => w.slice(i, i + 2) === 'LR');
  const sp = s => [...s].join(' ');
  function picture(start, dots) {
    const ws = words(start, dots);
    return `${FUN}start ${sp(start)}\n${dots.map(([k, p], i) => [sp(ws[i].slice(0, p)), k === '∪' ? '[η: -> R L]' : '[ε: L R -> ]', sp(ws[i].slice(p + (k === '∪' ? 0 : 2)))].filter(Boolean).join(' ')).join('\n')}`;
  }
  // The next move that makes the picture tidier: find a cup with a cap directly above it.
  function move(dots) {
    const i = dots.findIndex(([k], j) => k === '∪' && dots[j + 1]?.[0] === '∩');
    if (i < 0) return null;
    const [, p] = dots[i], [, q] = dots[i + 1], put = (...ds) => [...dots.slice(0, i), ...ds, ...dots.slice(i + 2)];
    if (q === p + 1) return { name: 'pull', snake: 'R', at: i, dots: put() };
    if (q === p - 1) return { name: 'pull', snake: 'L', at: i, dots: put() };
    return { name: 'slide', at: i, dots: q < p ? put(['∩', q], ['∪', p - 2]) : put(['∩', q - 2], ['∪', p]) };
  }
  const tidy = dots => { let n = 0, m; while ((m = move(dots))) { dots = m.dots; n++; } return { dots, moves: n }; };
  // Which ends are connected? Ends are b1, b2, … (bottom) and t1, t2, … (top), counted from the left.
  function connections(start, dots) {
    const joined = []; let n = 0, now = [...start].map((_, i) => ({ id: n++, end: `b${i + 1}` }));
    const ends = now.map(x => [x.id, x.end]);
    for (const [k, p] of dots) {
      if (k === '∪') { const a = { id: n++ }, b = { id: n++ }; joined.push([a.id, b.id]); now = [...now.slice(0, p), a, b, ...now.slice(p)]; }
      else { joined.push([now[p].id, now[p + 1].id]); now = [...now.slice(0, p), ...now.slice(p + 2)]; }
    }
    const group = Array.from({ length: n }, (_, i) => i), find = i => (group[i] === i ? i : find(group[i]));
    joined.forEach(([a, b]) => { group[find(a)] = find(b); });
    now.forEach((x, i) => ends.push([x.id, `t${i + 1}`]));
    const by = {}; ends.forEach(([id, e]) => (by[find(id)] ??= []).push(e));
    return Object.values(by).map(p => p.sort()).sort((a, b) => (a[0] < b[0] ? -1 : 1));
  }
  return { same, show, FAMS, HS, LISTS, routes, agree, breaker, ADJ, text, scan, SNAKES, STARTS, words, areas, cupPlaces, capPlaces, picture, move, tidy, connections };
})();

(() => {
  if (!window.CatsUI) return;
  const L = window.CatsLogicIII3_1, { button, mount, register } = window.CatsUI, draw = t => window.CatsStrings.render(t);
  const code = v => `<code>${v}</code>`, center = (html, w = 22) => `<div style="display:grid;grid-template-columns:minmax(0,${w}rem);justify-content:center;justify-items:center">${html}</div>`;
  const by = (xs, id) => xs.find(x => x.id === id);

  register('x3_1-partners', root => {
    let f = 'sort', h = 'neg', n = 0;
    mount(root, () => {
      const F = by(L.FAMS, f), H = by(L.HS, h), xs = L.LISTS[n], r = L.routes(F, H, xs), ok = L.same(r.hFirst, r.fFirst), bad = L.breaker(F, H);
      const cell = (a, b) => { const x = L.breaker(a, b); return `<td><button style="width:auto;min-width:2.4rem;padding:0 .5rem" data-cell="${a.id},${b.id}" aria-pressed="${a.id === f && b.id === h}" aria-label="${a.name} past ${b.name}: ${x ? 'fails for some list' : 'always slides'}">${x ? '✗' : '✓'}</button></td>`; };
      return `<h4>Which partners give a family away?</h4>
<p>A row is a family β, taken at the whole numbers. A column is a partner h, applied to every entry. ✓ means that the two orders agree for <b>every</b> list of whole numbers, and ✗ that they differ for some list. Click a cell.</p>
<div class="table"><table class="grid-table"><tr><th>β \\ h</th>${L.HS.map(b => `<th scope="col" class="${b.id === h ? 'hot' : ''}">${b.name}</th>`).join('')}</tr>
${L.FAMS.map(a => `<tr><th scope="row" class="${a.id === f ? 'hot' : ''}">${a.name}</th>${L.HS.map(b => cell(a, b)).join('')}</tr>`).join('')}</table></div>
<div class="bar"><span>List:</span>${L.LISTS.map((v, i) => button(L.show(v), i === n, `data-act="n:${i}"`)).join('')}${bad ? button('a list that breaks it', null, 'data-act="bad"') : ''}</div>
<div aria-live="polite"><div class="table"><table><tr><th>Order</th><th>start</th><th>half-way</th><th>end</th></tr>
<tr><td>first h, then β</td><td>${code(L.show(xs))}</td><td>${code(L.show(r.mapped))}</td><td class="${ok ? 'hot' : 'clash'}">${code(L.show(r.hFirst))}</td></tr>
<tr><td>first β, then h</td><td>${code(L.show(xs))}</td><td>${code(L.show(r.done))}</td><td class="${ok ? 'hot' : 'clash'}">${code(L.show(r.fFirst))}</td></tr></table></div>
<p>${ok ? (bad ? 'The orders agree <b>for this list</b>. For another list they do not, so h is not a good partner.' : F.natural ? 'The orders agree, for this and every other list.' : 'The orders agree, for this and every other list. This partner does not notice that the family is not natural.') : 'The orders differ. One such list is enough: this partner shows that the family is not natural.'}</p>
<p><b>${F.name}:</b> ${F.why}</p></div>`;
    }, d => {
      if (d.cell) { [f, h] = d.cell.split(','); return; }
      if (!d.act) return false;
      if (d.act !== 'bad') { n = +d.act.slice(2); return; }
      const F = by(L.FAMS, f), H = by(L.HS, h), i = L.LISTS.findIndex(xs => !L.agree(F, H, xs));
      n = i;
    });
  });

  register('x3_1-scan', root => {
    let a = 'free', s = 'R', c = 0, v = 0, at = 0;
    mount(root, () => {
      const A = by(L.ADJ, a), S = A[s], C = A.cups[c], P = L.SNAKES[s], r = L.scan(a, s, c, v), t = r.vals.map(L.text);
      const rows = [
        [`bottom: ${P.cuts[0]}`, '', 'the start', t[0]],
        [`between: ${P.cuts[1]}`, P.layers[0], S.cup, a === 'cur' && s === 'R' ? `${t[1]}, where u is the function ${t[0]}` : t[1]],
        [`top: ${P.cuts[2]}`, P.layers[1], S.cap, t[2]]];
      const end = r.straight
        ? (C.good ? '<span class="ok">✓ Straight.</span> The value at the top is the value at the bottom. With this cup it is so for every start.' : '<span class="ok">✓ Back at the start</span>, but only by luck, for this one value. Try another start.')
        : `<span class="no">✗ Not straight.</span> ${C.fail[s]} The picture is the same as before, and the equation is false.`;
      return `<h4>Scan a snake</h4>
<p>Choose an adjunction and a cup. Then move the line up, one dot at a time.</p>
<div class="bar"><span>Adjunction:</span>${L.ADJ.map(x => button(x.name, x.id === a, `data-act="a:${x.id}"`)).join('')}</div>
<div class="bar"><span>Snake:</span>${['R', 'L'].map(x => button(`of ${x}`, x === s, `data-act="s:${x}"`)).join('')}</div>
<div class="bar"><span>Cup:</span>${A.cups.map((x, i) => button(x.name + (x.good ? '' : ' (careless)'), i === c, `data-act="c:${i}"`)).join('')}</div>
<div class="bar"><span>Start:</span>${S.starts.map((x, i) => button(L.text(x), i === v, `data-act="v:${i}"`)).join('')}</div>
<div class="cols"><div>${center(draw(P.pic), 15)}</div>
<div aria-live="polite"><div class="table"><table><tr><th>Line at</th><th>Dot below it</th><th>What it does</th><th>Value</th></tr>
${rows.slice(0, at + 1).map((x, i) => `<tr${i === at ? ' class="hot"' : ''}><td>${x[0]}</td><td>${x[1]}</td><td>${x[2]}</td><td>${code(x[3])}</td></tr>`).reverse().join('')}</table></div>
${at === 2 ? `<p>${end}</p>` : ''}</div></div>
<div class="bar">${button('Line up', null, `data-act="up"${at < 2 ? '' : ' disabled'}`)}${button('Line down', null, `data-act="down"${at ? '' : ' disabled'}`)}</div>
<p>Taken at ${S.at}. Read the table from the bottom, like the picture.</p>`;
    }, d => {
      if (!d.act) return false;
      const [k, x] = d.act.split(':');
      if (k === 'up') at = Math.min(2, at + 1); else if (k === 'down') at = Math.max(0, at - 1);
      else if (k === 'c') c = +x; else if (k === 'v') { v = +x; at = 0; }
      else { if (k === 'a') { a = x; c = 0; } else s = x; v = 0; at = 0; }
    });
  });

  register('x3_1-tidy', root => {
    let s = 0, dots = [['∪', 1], ['∪', 3], ['∩', 2], ['∩', 0]], past = [], note = '';
    mount(root, () => {
      const S = L.STARTS[s], w = L.words(S.word, dots).at(-1), m = L.move(dots), conns = L.connections(S.word, dots);
      const spaced = x => ([...x].join(' ') || 'nothing'), full = dots.length >= 6, wide = w.length >= 7;
      const cups = L.cupPlaces(w, S.right), caps = L.capPlaces(w);
      const place = p => (!w ? 'here' : p === 0 ? 'far left' : p === w.length ? 'far right' : `between ${p} and ${p + 1}`);
      const end = e => `${e[0] === 'b' ? 'bottom' : 'top'} ${e.slice(1)}`;
      const pic = S.word || dots.length ? center(draw(L.picture(S.word, dots)), 24) : '<p style="text-align:center">An empty picture, all in the area C. Add a cup.</p>';
      return `<h4>Wind the strings, then tidy up</h4>
<p>Put cups and caps on top of the picture. The strings at the top are counted from the left.</p>
<div class="bar"><span>Start with:</span>${L.STARTS.map((x, i) => button(spaced(x.word), i === s, `data-act="s:${i}"`)).join('')}</div>
${pic}
<div class="bar"><span>Add a cup:</span>${cups.length ? cups.map(p => button(place(p), null, `data-act="u:${p}"${full || wide ? ' disabled' : ''}`)).join('') : 'no area C at the top'}</div>
<div class="bar"><span>Add a cap:</span>${caps.length ? caps.map(p => button(`on ${p + 1} and ${p + 2}`, null, `data-act="n:${p}"${full ? ' disabled' : ''}`)).join('') : 'no neighbours L R at the top'}</div>
<div class="bar">${button('Tidy, one move', null, `data-act="tidy"${m ? '' : ' disabled'}`)}${button('Undo', null, `data-act="undo"${past.length ? '' : ' disabled'}`)}${button('Remove all dots', null, `data-act="s:${s}"`)}</div>
<div aria-live="polite">${note ? `<p>${note}</p>` : ''}
<p><b>${m ? 'Not tidy yet:' : 'Tidy:'}</b> ${m ? `the dot on level ${m.at + 1} is a cup with a cap directly above it.` : dots.length ? 'no cap is higher than a cup.' : 'there are no cups and caps.'}${full ? ' (Six dots are the limit here.)' : wide ? ' (No more cups: seven strings are enough.)' : ''}</p>
<p><b>Connected:</b> ${conns.length ? conns.map(c => c.map(end).join(' – ')).join('; ') : 'no ends at all'}. ${m || note ? 'Tidying never changes this line.' : ''}</p></div>`;
    }, d => {
      if (!d.act) return false;
      const [k, x] = d.act.split(':'), S = L.STARTS[s];
      if (k === 's') { s = +x; dots = []; past = []; note = ''; return; }
      if (k === 'undo') { dots = past.pop(); note = ''; return; }
      past.push(dots);
      if (k === 'tidy') {
        const m = L.move(dots); dots = m.dots;
        note = m.name === 'slide' ? '<span class="ok">Slide.</span> The cap shared no string with the cup below it, so it went down past the cup. This is free.' : `<span class="ok">Pull.</span> The cup and the cap shared one string. This was the snake of ${m.snake}, and it is now a bare string ${m.snake}.`;
      } else { note = ''; dots = [...dots, [k === 'u' ? '∪' : '∩', +x]]; }
    });
  });
})();
