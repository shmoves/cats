// Lecture II 7.2: comonads categorically, comonoids, the store comonad. Pure logic first, tested in test/II/7.2.test.mjs.
window.CatsLogicII7_2 = (() => {
  const same = (x, y) => JSON.stringify(x) === JSON.stringify(y);

  /* ---- Six ways to duplicate a list with at least one entry ---- */
  const tails = xs => xs.map((_, i) => xs.slice(i));
  const DUPS = [
    { id: 'tails', name: 'the list from every place on', dup: tails },
    { id: 'round', name: 'once round from every place', dup: xs => xs.map((_, i) => [...xs.slice(i), ...xs.slice(0, i)]) },
    { id: 'pairs', name: 'the whole list, then pairs of neighbours', dup: xs => xs.map((_, i) => (i ? xs.slice(i, i + 2) : xs)) },
    { id: 'repeat', name: 'the whole list at every place', dup: xs => xs.map(() => xs) },
    { id: 'single', name: 'every entry alone', dup: xs => xs.map(x => [x]) },
    { id: 'wrap', name: 'the whole list, once', dup: xs => [xs] },
  ];
  // Each law gives two routes, as lists of stations. The law holds if the last stations are equal.
  const LAWS = {
    outside: (d, xs) => [[xs, d(xs), d(xs)[0]], [xs]],
    inside: (d, xs) => [[xs, d(xs), d(xs).map(v => v[0])], [xs]],
    square: (d, xs) => [[xs, d(xs), d(d(xs))], [xs, d(xs), d(xs).map(d)]],
  };
  const holdsAt = (law, d, xs) => { const [p, q] = LAWS[law](d, xs); return same(p.at(-1), q.at(-1)); };
  const upTo = n => Array.from({ length: n }, (_, i) => Array.from({ length: i + 1 }, (_, j) => j + 1));
  const failure = (law, d, n = 5) => upTo(n).find(xs => !holdsAt(law, d, xs)) ?? null;   // the entries do not matter, only the length
  const show = x => (Array.isArray(x) ? `[${x.map(show).join(', ')}]` : String(x));

  /* ---- Comonoids on {a, b}: split(x) = (f x, g x) ---- */
  const splitLaws = (f, g) => ({
    left: x => g[x],                                         // throw the first half away
    right: x => f[x],                                        // throw the second half away
    one: x => [f[f[x]], [g[f[x]], g[x]]],                    // split the first half again, move the brackets
    two: x => [f[x], [f[g[x]], g[g[x]]]],                    // split the second half again
  });
  const splitOk = (f, g) => {
    const l = splitLaws(f, g), all = p => f.every((_, x) => p(x));
    return { left: all(x => l.left(x) === x), right: all(x => l.right(x) === x), coassoc: all(x => same(l.one(x), l.two(x))) };
  };
  const pairs = [[0, 0], [0, 1], [1, 0], [1, 1]];
  const splitCount = () => {
    const c = { total: 0, left: 0, right: 0, coassoc: 0, all: 0 };
    for (const f of pairs) for (const g of pairs) { const o = splitOk(f, g); c.total++; for (const k of ['left', 'right', 'coassoc']) if (o[k]) c[k]++; if (o.left && o.right && o.coassoc) c.all++; }
    return c;
  };

  /* ---- Stores with finitely many places: { u: entries, s: place } ---- */
  const make = (n, f, s) => ({ u: Array.from({ length: n }, (_, t) => f(t)), s });
  const extract = w => w.u[w.s];
  const mapS = (f, w) => ({ u: w.u.map(f), s: w.s });
  const STORE_DUPS = [
    { id: 'good', name: 'move the position to the place', dup: w => make(w.u.length, t => ({ u: w.u, s: t }), w.s) },
    { id: 'copy', name: 'copy without moving', dup: w => make(w.u.length, () => w, w.s) },
    { id: 'reset', name: 'move, but start again at the first place', dup: w => make(w.u.length, t => ({ u: w.u, s: t }), 0) },
  ];
  const storeOk = (d, w) => ({ outside: same(extract(d(w)), w), inside: same(mapS(extract, d(w)), w), square: same(d(d(w)), mapS(d, d(w))) });
  const extend = (f, w) => make(w.u.length, t => f({ u: w.u, s: t }), w.s);

  /* ---- Rules with a neighbourhood ---- */
  const TOWNS = ['a', 'b', 'c', 'd', 'e'], ROADS = [[1], [0, 2, 3], [1, 3], [1, 2, 4], [3]];
  const near = w => ROADS[w.s].map(t => w.u[t]);
  const RULES = [
    { id: 'max', name: 'the largest among me and my neighbours', uses: 'my entry and those of my neighbours', f: w => Math.max(extract(w), ...near(w)) },
    { id: 'more', name: 'how many neighbours have more than I?', uses: 'my entry and those of my neighbours', f: w => near(w).filter(x => x > extract(w)).length },
    { id: 'rank', name: 'how far below the largest of all am I?', uses: 'my entry and the whole table', f: w => Math.max(...w.u) - extract(w) },
    { id: 'half', name: 'half of my entry, rounded down', uses: 'only my own entry, so this rule is an ordinary function, and extending it is the same as mapping it', f: w => Math.floor(extract(w) / 2) },
    { id: 'close', name: 'town d becomes 0, all others stay', uses: 'my entry and my place. No ordinary function on numbers can do this, because it does not know where it is', f: w => (w.s === 3 ? 0 : extract(w)) },
  ];
  const N = 5, touching = p => Array.from({ length: N * N }, (_, q) => q).filter(q => q !== p && Math.abs(Math.floor(q / N) - Math.floor(p / N)) <= 1 && Math.abs(q % N - p % N) <= 1);
  const alive = w => touching(w.s).filter(q => w.u[q]).length;
  const life = w => (alive(w) === 3 || (extract(w) && alive(w) === 2) ? 1 : 0);
  const board = cells => Array.from({ length: N * N }, (_, i) => (cells.includes(i) ? 1 : 0));
  const BOARDS = { 'three in the middle': board([11, 12, 13]), 'three at the wall': board([1, 2, 3]), 'a square': board([6, 7, 11, 12]), 'a glider': board([1, 7, 10, 11, 12]) };

  return { same, DUPS, LAWS, holdsAt, failure, show, splitLaws, splitOk, splitCount, extract, mapS, STORE_DUPS, storeOk, extend, TOWNS, ROADS, RULES, N, touching, alive, life, BOARDS };
})();

(() => {
  if (!window.CatsUI) return;
  const L = window.CatsLogicII7_2, { button, mount, verdict, register } = window.CatsUI;

  register('x7_2-turn', root => {
    const TEXT = {
      outside: { name: 'the outer layer', monad: ['wrap the whole, then flatten', '[1, 2] → [[1, 2]] → [1, 2]'], co: ['ε at W A, after δ', 'δ: duplicate', 'ε: take the first entry'] },
      inside: { name: 'the inner layer', monad: ['wrap every entry, then flatten', '[1, 2] → [[1], [2]] → [1, 2]'], co: ['W ε, after δ', 'δ: duplicate', 'W ε: the first entry of each'] },
      square: { name: 'three layers', monad: ['flatten outside or inside first, then flatten', '[[[1], [2]], [[3]]] → [1, 2, 3]'], co: ['δ at W A, or W δ, after δ', 'δ: duplicate', ''] },
    };
    const INPUT = [[1, 2, 3, 4], [1, 2, 3], [1, 2], [7]];
    let id = 'tails', law = 'outside', i = 1;
    const table = (names, route) => `<div class="table"><table><tr>${names.map(n => `<th>${n}</th>`).join('')}</tr><tr>${route.map(x => `<td>${L.show(x)}</td>`).join('')}</tr></table></div>`;
    mount(root, () => {
      const d = L.DUPS.find(x => x.id === id), t = TEXT[law], xs = INPUT[i], [p, q] = L.LAWS[law](d.dup, xs), ok = L.same(p.at(-1), q.at(-1));
      const all = Object.keys(TEXT).map(k => [k, L.failure(k, d.dup)]), good = all.every(([, f]) => !f);
      return `<h4>Three laws, read from the other end</h4>
<p>Choose a candidate for δ, a law and a list. ε is always “take the first entry”.</p>
<div class="bar">${L.DUPS.map(x => button(x.name, x.id === id, `data-act="dup:${x.id}"`)).join('')}</div>
<div class="bar"><b>Law</b> ${Object.entries(TEXT).map(([k, v]) => button(v.name, k === law, `data-act="law:${k}"`)).join('')}</div>
<div class="bar"><b>List</b> ${INPUT.map((x, k) => button(L.show(x), k === i, `data-act="in:${k}"`)).join('')}</div>
<p><b>The monad law</b> (lists): ${t.monad[0]}. Example: ${t.monad[1]}.<br><b>The comonad law</b>: ${t.co[0]}.</p>
${law === 'square' ? `${table(['start', 'δ: duplicate', 'δ at W A: duplicate the list of lists'], p)}${table(['start', 'δ: duplicate', 'W δ: duplicate each entry'], q)}` : table(['start', t.co[1], t.co[2]], p)}
<ul class="checks" aria-live="polite"><li>${verdict(ok, law === 'square' ? (ok ? 'Both ways end in the same place.' : 'The two ways end in different places.') : ok ? `Back at ${L.show(xs)}.` : `This is not ${L.show(xs)}.`)}</li>
${all.map(([k, f]) => `<li>${verdict(!f, `Law “${TEXT[k].name}”: ${f ? `fails, for example at ${L.show(f)}` : 'holds for every list'}.`)}</li>`).join('')}
<li>${good ? '<b>This δ makes a comonad.</b>' : 'So this δ does not make a comonad.'}</li></ul>`;
    }, e => {
      const [k, v] = (e.act ?? '').split(':');
      if (k === 'dup') id = v; else if (k === 'law') law = v; else if (k === 'in') i = +v; else return false;
    });
  });

  register('x7_2-split', root => {
    const el = ['a', 'b'], count = L.splitCount();
    let f = [1, 0], g = [0, 1];
    const pr = v => (Array.isArray(v) ? `(${v.map(pr).join(', ')})` : el[v]);
    mount(root, () => {
      const l = L.splitLaws(f, g), ok = L.splitOk(f, g), all = ok.left && ok.right && ok.coassoc;
      const row = (name, good, x, got, want) => `<td class="${good ? '' : 'clash'}">${got}${good ? '' : `, and not ${want}`}</td>`;
      const bad = [!ok.left && 'the left law fixes the second half', !ok.right && 'the right law fixes the first half'].filter(Boolean);
      return `<h4>Can you find another comonoid?</h4>
<p>M = {a, b}. Choose how δ splits each element into a pair. Press a letter to change it. For ε there is no choice: everything goes to ().</p>
<div class="bar">${el.map((e, x) => `<span>δ(${e}) = ( ${button(el[f[x]], null, `data-act="f${x}" aria-label="first half of the split of ${e}, now ${el[f[x]]}"`)} , ${button(el[g[x]], null, `data-act="g${x}" aria-label="second half of the split of ${e}, now ${el[g[x]]}"`)} )</span>`).join(' &nbsp; ')}</div>
<div class="table"><table><tr><th>start</th><th>split, drop the first half</th><th>split, drop the second half</th><th>split, split the first half</th><th>split, split the second half</th></tr>
${el.map((e, x) => `<tr><td>${e}</td>${row('left', l.left(x) === x, x, el[l.left(x)], e)}${row('right', l.right(x) === x, x, el[l.right(x)], e)}<td class="${L.same(l.one(x), l.two(x)) ? '' : 'clash'}">${pr(l.one(x))}</td><td class="${L.same(l.one(x), l.two(x)) ? '' : 'clash'}">${pr(l.two(x))}</td></tr>`).join('')}</table></div>
<ul class="checks" aria-live="polite"><li>${verdict(ok.left, `Left counit law ${ok.left ? 'holds' : 'fails'}.`)}</li><li>${verdict(ok.right, `Right counit law ${ok.right ? 'holds' : 'fails'}.`)}</li><li>${verdict(ok.coassoc, `Coassociativity ${ok.coassoc ? 'holds' : 'fails'} (brackets moved to the right on both sides).`)}</li>
<li>${all ? '<b>A comonoid.</b> δ(x) = (x, x). It is the only one.' : bad.length ? `Look at the halves: ${bad.join(', and ')}.` : ''}</li></ul>
<p>Of all ${count.total} ways to split: ${count.left} satisfy the left law, ${count.right} the right law, ${count.coassoc} coassociativity, and <b>${count.all}</b> all three.</p>`;
    }, e => {
      const m = /^([fg])([01])$/.exec(e.act ?? ''); if (!m) return false;
      const h = m[1] === 'f' ? f : g; h[+m[2]] = 1 - h[+m[2]];
    });
  });

  register('x7_2-store', root => {
    const DAY = ['Mon', 'Tue', 'Wed', 'Thu'];
    let w = { u: [12, 15, 9, 11], s: 1 }, id = 'good';
    const card = (v, hot) => `<div class="table" style="margin:0"><table><tr>${DAY.map((d, t) => `<th class="${t === v.s ? 'hot' : ''}">${t === v.s ? '▾ ' : ''}${d}</th>`).join('')}</tr><tr>${v.u.map((x, t) => `<td class="${t === v.s ? 'hot' : ''}">${x}</td>`).join('')}</tr></table></div>`;
    mount(root, () => {
      const d = L.STORE_DUPS.find(x => x.id === id), dd = d.dup(w), ok = L.storeOk(d.dup, w), out = L.extract(dd), inn = L.mapS(L.extract, dd);
      const why = { good: 'All three laws hold, for every table and every position.', copy: 'Every small table points at the same day. The information “which place am I?” is lost, so reading each small table gives the same number everywhere. (The second law seems to hold only if all entries of the table happen to be equal.)', reset: 'The big table has forgotten where we were. If the position is the first place, the first two laws do not notice this. The third law always does.' }[id];
      return `<h4>A table with a position</h4>
<p>A store: temperatures for four days, and a position ▾. Press a day to move the position, and change the number there.</p>
<div class="bar">${DAY.map((n, t) => button(`${n}: ${w.u[t]}`, t === w.s, `data-act="s:${t}"`)).join('')} ${button('− 1', null, `data-act="dec"${w.u[w.s] <= 0 ? ' disabled' : ''} aria-label="lower the number at ${DAY[w.s]}"`)}${button('+ 1', null, `data-act="inc"${w.u[w.s] >= 40 ? ' disabled' : ''} aria-label="raise the number at ${DAY[w.s]}"`)}</div>
<p><b>ε</b> reads the entry at the position: <b>${L.extract(w)}</b>.</p>
<div class="bar"><b>δ</b> ${L.STORE_DUPS.map(x => button(x.name, x.id === id, `data-act="dup:${x.id}"`)).join('')}</div>
<p>δ makes a table whose entries are stores. Its own position ▾ is ${DAY[dd.s]}.</p>
<div class="table"><table><tr><th>place</th><th>entry: a table with its own position</th><th>ε of the entry</th></tr>${dd.u.map((v, t) => `<tr><th scope="row" class="${t === dd.s ? 'hot' : ''}">${t === dd.s ? '▾ ' : ''}${DAY[t]}</th><td>${card(v)}</td><td>${L.extract(v)}</td></tr>`).join('')}</table></div>
<ul class="checks" aria-live="polite">
<li>${verdict(ok.outside, `<b>ε after δ</b> takes the entry at ▾ ${DAY[dd.s]}: a table with position ${DAY[out.s]}. ${ok.outside ? 'That is the store we started with.' : `We started with position ${DAY[w.s]}.`}`)}</li>
<li>${verdict(ok.inside, `<b>W ε after δ</b> reads the last column: ${inn.u.join(', ')}, with position ${DAY[inn.s]}. ${ok.inside ? 'Again the store we started with.' : `We started with ${w.u.join(', ')}, position ${DAY[w.s]}.`}`)}</li>
<li>${verdict(ok.square, `<b>δ twice</b>: outside or inside, ${ok.square ? 'the results are equal' : 'the results differ'}.`)}</li>
<li>${why}</li></ul>`;
    }, e => {
      const [k, v] = (e.act ?? '').split(':');
      if (k === 's') w.s = +v; else if (k === 'dup') id = v; else if (k === 'inc') w.u[w.s]++; else if (k === 'dec') w.u[w.s]--; else return false;
    });
  });

  register('x7_2-rules', root => {
    const POS = [[45, 60], [155, 60], [155, 170], [270, 115], [380, 115]], START = [9, 0, 2, 4, 1];
    let world = 'towns', rule = 'max', w = { u: [...START], s: 1 }, b = { u: [...L.BOARDS['three in the middle']], s: 12 }, shape = 'three in the middle', steps = 0;
    const towns = () => {
      const r = L.RULES.find(x => x.id === rule), next = L.extend(r.f, w), T = L.TOWNS, me = T[w.s], n = L.ROADS[w.s];
      let s = '';
      L.ROADS.forEach((ts, i) => ts.filter(t => t > i).forEach(t => { const hot = i === w.s || t === w.s; s += `<line x1="${POS[i][0]}" y1="${POS[i][1]}" x2="${POS[t][0]}" y2="${POS[t][1]}" style="stroke:var(--${hot ? 'cat' : 'line'});stroke-width:${hot ? 3 : 2}"/>`; }));
      POS.forEach(([x, y], i) => { const at = i === w.s, by = n.includes(i); s += `<g role="button" tabindex="0" data-act="s:${i}" aria-pressed="${at}" aria-label="town ${T[i]}, entry ${w.u[i]}" style="cursor:pointer"><circle cx="${x}" cy="${y}" r="24" style="fill:var(--${at ? 'cat-bg' : 'panel'});stroke:var(--${at || by ? 'cat' : 'soft'});stroke-width:${at ? 3 : 1.5}"/><text x="${x}" y="${y + 6}" style="font:600 17px var(--sans);fill:var(--ink);text-anchor:middle">${w.u[i]}</text><text x="${x}" y="${y + (i === 2 ? 42 : -30)}" style="font:14px var(--sans);fill:var(--soft);text-anchor:middle">${T[i]}</text></g>`; });
      return `<p>Each town has a number. Press a town to put the position there.</p>
<div class="bar">${L.RULES.map(x => button(x.name, x.id === rule, `data-act="rule:${x.id}"`)).join('')}</div>
<svg viewBox="0 0 425 220" style="max-width:27rem" role="group" aria-label="Five towns and their roads. The position is ${me}.">${s}</svg>
<div class="bar">${button('− 1', null, `data-act="dec"${w.u[w.s] <= 0 ? ' disabled' : ''} aria-label="lower the number of town ${me}"`)}${button('+ 1', null, `data-act="inc"${w.u[w.s] >= 20 ? ' disabled' : ''} aria-label="raise the number of town ${me}"`)}${button('Extend: use the rule in every town at once', null, 'data-act="step"')}${button('Start again', null, 'data-act="reset"')}</div>
<div class="table"><table><tr><th>town</th>${T.map((t, i) => `<th class="${i === w.s ? 'hot' : ''}">${i === w.s ? '▾ ' : ''}${t}</th>`).join('')}</tr><tr><th scope="row">now</th>${w.u.map(x => `<td>${x}</td>`).join('')}</tr><tr><th scope="row">after extend</th>${next.u.map((x, i) => `<td class="${i === w.s ? 'hot' : ''}">${x}</td>`).join('')}</tr></table></div>
<ul class="checks" aria-live="polite"><li><b>The rule at ${me}</b> answers ${r.f(w)}. Neighbours of ${me}: ${n.map(t => `${T[t]} with ${w.u[t]}`).join(', ')}. What it uses: ${r.uses}.</li>
<li>${L.same(next.u, w.u) ? 'Extending changes nothing any more.' : 'All five answers are computed from the row “now”. No town sees a new number.'}</li><li>Steps so far: ${steps}.</li></ul>`;
    };
    const lifeView = () => {
      const next = L.extend(L.life, b), k = L.alive(b), on = b.u[b.s], T = L.touching(b.s), at = p => `row ${Math.floor(p / L.N) + 1}, column ${p % L.N + 1}`, U = 44;
      const cells = b.u.map((v, p) => { const x = p % L.N * U + 3, y = Math.floor(p / L.N) * U + 3; return `<g role="button" tabindex="0" data-act="cell:${p}" aria-pressed="${!!v}" aria-label="${at(p)}, ${v ? 'alive' : 'dead'}" style="cursor:pointer"><rect x="${x}" y="${y}" width="${U - 4}" height="${U - 4}" rx="5" style="fill:var(--${v ? 'cat' : T.includes(p) ? 'cat-bg' : 'panel'});stroke:var(--${p === b.s ? 'ink' : 'line'});stroke-width:${p === b.s ? 3 : 1.5}"/></g>`; }).join('');
      const reason = on ? (k === 2 || k === 3 ? 'it lives on' : k < 2 ? 'it dies: too few' : 'it dies: too many') : k === 3 ? 'it comes to life: exactly three' : 'it stays dead: that needs exactly three';
      return `<p>Life on a board with walls. Press a cell to switch it and to put the position there.</p>
<div class="bar">${Object.keys(L.BOARDS).map(n => button(n, n === shape, `data-act="shape:${n}"`)).join('')}</div>
<svg viewBox="0 0 ${L.N * U + 2} ${L.N * U + 2}" style="max-width:15rem" role="group" aria-label="Board of ${L.N} by ${L.N} cells. The position is ${at(b.s)}.">${cells}</svg>
<div class="bar">${button('Extend: use the rule in every cell at once', null, 'data-act="step"')}</div>
<ul class="checks" aria-live="polite"><li><b>The rule at ${at(b.s)}</b> (thick frame): the cell is ${on ? 'alive' : 'dead'}. It touches ${T.length} cells (shaded), ${k} of them alive, so ${reason}.</li>
<li>${b.u.every(x => !x) ? 'The board is empty, and it stays empty.' : L.same(next.u, b.u) ? 'Extending changes nothing any more.' : `Alive now: ${b.u.reduce((x, y) => x + y)}. After extend: ${next.u.reduce((x, y) => x + y)}.`}</li><li>Steps so far: ${steps}.</li></ul>`;
    };
    mount(root, () => `<h4>One rule for one place, extended to all places</h4>
<div class="bar">${button('Five towns', world === 'towns', 'data-act="world:towns"')}${button('A board', world === 'board', 'data-act="world:board"')}</div>${world === 'towns' ? towns() : lifeView()}`, e => {
      const [k, v] = (e.act ?? '').split(':');
      if (k === 'world') { if (world !== v) steps = 0; world = v; }
      else if (k === 'rule') { rule = v; steps = 0; }
      else if (k === 's') w.s = +v;
      else if (k === 'inc') w.u[w.s]++;
      else if (k === 'dec') w.u[w.s]--;
      else if (k === 'reset') { w = { u: [...START], s: w.s }; steps = 0; }
      else if (k === 'shape') { shape = v; b = { u: [...L.BOARDS[v]], s: b.s }; steps = 0; }
      else if (k === 'cell') { b.s = +v; b.u[b.s] = 1 - b.u[b.s]; shape = null; steps = 0; }
      else if (k === 'step') { steps++; shape = null; if (world === 'towns') w = L.extend(L.RULES.find(x => x.id === rule).f, w); else b = L.extend(L.life, b); }
      else return false;
    });
  });
})();
