// Interactive parts of lecture III 2.1. CatsLogic2_1 is pure and tested in test/III/2.1.test.mjs.
window.CatsLogic2_1 = (() => {
  /* ----- One situation, drawn in the old and in the new way ----- */
  // `right` functors C -> D (1 to 3) and `left` functors D -> E (0 to 3, 0 means: no second column).
  const F = ['F', 'F′', 'F″'], G = ['G', 'G′', 'G″'], A = ['α', 'α′'], B = ['β', 'β′'];
  const DECL = [...F.map(f => `functor ${f} : C -> D`), ...G.map(g => `functor ${g} : D -> E`)].join('\n');
  function strings(right, left) {
    const lines = [], wires = left ? ['G', 'F'] : ['F'], dots = [];
    for (let i = 0; i < Math.max(right, left) - 1; i++) {
      const cell = (n, names, ds) => {
        if (!n) return [];
        if (i >= n - 1) return [names[n - 1]];
        dots.push(ds[i]); wires.push(names[i + 1]);
        return [`[${ds[i]}: ${names[i]} -> ${names[i + 1]}]`];
      };
      lines.push([...cell(left, G, B), ...cell(right, F, A)].join(' '));
    }
    return { text: `${DECL}\nstart ${left ? 'G F' : 'F'}\n${lines.join('\n')}`, wires, dots };
  }
  function parts(right, left) {
    const f = F.slice(0, right), g = G.slice(0, left);
    return { categories: left ? ['E', 'D', 'C'] : ['D', 'C'], functors: [...f, ...g], transformations: [...A.slice(0, right - 1), ...B.slice(0, Math.max(0, left - 1))] };
  }
  // Functors from the bottom up, evenly spaced around the line on which the categories sit.
  const heights = n => Array.from({ length: n }, (_, i) => (n === 1 ? 0 : -56 + (112 * i) / (n - 1)));
  function oldSvg(right, left, { mode = 'old', pick = null } = {}) {
    const S = 170, X = left ? { E: 40, D: 40 + S, C: 40 + 2 * S } : { D: 40, C: 40 + S }, W = 80 + S * (left ? 2 : 1), Y = 100, both = mode === 'both';
    const hot = n => n === pick, col = { C: 'r0', D: 'r1', E: 'r2' };
    let areas = '', arrows = '', text = '', over = '';
    const column = (n, from, to, names, ds) => {
      if (!n) return;
      const x1 = X[from], x2 = X[to], mid = (x1 + x2) / 2, hs = heights(n);
      hs.forEach((h, i) => {
        const y1 = Y - Math.sign(h) * 12, d = `M${x1 - 16},${y1} Q${mid},${Y - 2 * h} ${x2 + 20},${y1}`;
        arrows += `<g class="arr cat"><path d="${d}" marker-end="url(#mo)"${hot(names[i]) ? ' style="stroke-width:5"' : ''}/><text x="${mid + (both ? 20 : 0)}" y="${Y - h + (h < 0 ? 20 : -8)}"${hot(names[i]) ? ' style="font-weight:700"' : ''}>${names[i]}</text></g>`;
        if (i + 1 < n) {
          const y = Y - (h + hs[i + 1]) / 2;
          if (both) over += `<circle cx="${mid}" cy="${y}" r="${hot(ds[i]) ? 9 : 5}"/><text class="dot" x="${mid - 16}" y="${y + 5}">${ds[i]}</text>`;
          else text += `<g class="arr"><text x="${mid - (n === 3 ? 26 : 0)}" y="${y + 6}" style="font-style:normal;${hot(ds[i]) ? 'font-size:25px;fill:var(--cat)' : ''}">⇑ ${ds[i]}</text></g>`;
        }
      });
      if (both) over = `<path d="M${mid},4 V196" class="str"/>` + over;
    };
    column(right, 'C', 'D', F, A); column(left, 'D', 'E', G, B);
    if (both) {
      const cuts = [0, ...(left ? [(X.E + X.D) / 2] : []), (X.D + X.C) / 2, W], names = left ? ['E', 'D', 'C'] : ['D', 'C'];
      names.forEach((n, i) => { areas += `<rect class="${col[n]}" x="${cuts[i]}" y="4" width="${cuts[i + 1] - cuts[i]}" height="192"${hot(n) ? ' style="fill:var(--cat);opacity:.3"' : ''}/>`; });
    }
    for (const [n, x] of Object.entries(X)) text += `<text class="node" x="${x}" y="${Y + 7}"${hot(n) ? ' style="fill:var(--cat);font-weight:700;font-size:28px"' : ''}>${n}</text>`;
    const p = parts(right, left);
    return `<svg class="${both ? 'strings x21' : ''}" viewBox="0 0 ${W} 200" style="max-width:${W * 1.1}px" role="img" aria-label="${both ? 'Old and new picture on top of each other' : 'Old picture'}: functors ${p.functors.join(', ')}; transformations ${p.transformations.join(', ') || 'none'}"><defs><marker id="mo" viewBox="0 0 10 10" refX="8" refY="5" markerWidth="8" markerHeight="8" markerUnits="userSpaceOnUse" orient="auto"><path d="M1,1 L9,5 L1,9" class="head"/></marker></defs>${areas}${arrows}${over}${text}</svg>`;
  }
  // Make one part of a rendered string diagram stand out.
  function mark(svg, s, pick) {
    const nth = (re, k, sub) => { let n = -1; return svg.replace(re, m => (++n === k ? sub(m) : m)); };
    if ('CDE'.includes(pick)) return svg.replaceAll(`class="r${'CDE'.indexOf(pick)}"`, m => `${m} style="fill:var(--cat);opacity:.3"`);
    if (s.wires.includes(pick)) return nth(/<polyline /g, s.wires.indexOf(pick), m => `${m}style="stroke:var(--cat);stroke-width:5" `);
    if (s.dots.includes(pick)) return nth(/ r="5"/g, s.dots.indexOf(pick), () => ' r="9"');
    return svg;
  }

  /* ----- Translate ----- */
  const T = (body, decl = DECL) => `${decl}\n${body}`;
  const three = `functor F : C -> D\nfunctor G : C -> D\nfunctor H : C -> D`;
  const joined = `functor F : C -> D\nfunctor G : D -> E\nfunctor H : C -> E`;
  // The first option is the right one; the widget shows them in the order `show`.
  const ROUNDS = [
    { ask: 'Old picture. Which string diagram says the same?', old: [1, 1], show: [1, 0, 2], options: [
      { strings: T('start G F'), why: 'Three areas for three categories, two strings for two functors. F goes from C to D, so its string has C on the right and D on the left.' },
      { strings: 'functor G : C -> D\nfunctor F : D -> E\nstart F G', why: 'Read it from right to left: this G starts in C and ends in D. That is a composite F ∘ G of other functors.' },
      { strings: 'functor F : C -> D\nstart F\n[G: F -> F]', why: 'Here G is a dot, so it would be a natural transformation from F to F. A functor is an arrow in the old picture and a string in the new one.' }] },
    { ask: 'Which formula does this picture show?', strings: `${three}\nstart F\n[α: F -> G]`, show: [2, 1, 0], options: [
      { text: 'α : F ⇒ G', why: 'From the bottom up: the string F arrives at the dot α, and the string G leaves it.' },
      { text: 'α : G ⇒ F', why: 'That is what you get if you read from the top down. This course reads from the bottom up.' },
      { text: 'α : D ⇒ C', why: 'D and C are the areas left and right of the string. They are categories, and a natural transformation goes between functors.' }] },
    { ask: 'Formula: β · α, for α : F ⇒ G and β : G ⇒ H. Which picture?', show: [1, 2, 0], options: [
      { strings: `${three}\nstart F\n[α: F -> G]\n[β: G -> H]`, why: 'α happens first, so it is the lower dot. The dots meet at the string G, and on both sides the areas D and C stay the same.' },
      { strings: `${three}\nstart F\n[β: F -> G]\n[α: G -> H]`, why: 'This is α · β: here β is the lower dot, so it happens first. The types are also exchanged.' },
      { strings: 'functor F : C -> D\nfunctor F′ : C -> D\nfunctor G : D -> E\nfunctor G′ : D -> E\nstart G F\n[β: G -> G′] [α: F -> F′]', why: 'Two dots on two strings: this is a horizontal composite. In β · α both dots sit on one string.' }] },
    { ask: 'Old picture. Which string diagram says the same?', old: [2, 2], show: [2, 0, 1], options: [
      { strings: T('start G F\n[β: G -> G′] [α: F -> F′]'), why: 'Between two arrows of the old picture lies a surface with ⇑ in it, and it shrinks to a dot. There are two such surfaces, on two different strings.' },
      { strings: T('start G F\n[β: G F -> G′ F′]'), why: 'One dot that takes two strings and gives two strings. It has the right ends, but it hides that the transformation is made of two parts.' },
      { strings: T('start F\n[α: F -> F′]\n[α′: F′ -> F″]'), why: 'Two dots on one string: that is a vertical composite, and it has two categories. The old picture has three.' }] },
    { ask: 'Which formula does this picture show?', strings: 'functor F : C -> D\nfunctor G : D -> E\nfunctor G′ : D -> E\nstart G F\n[β: G -> G′] F', show: [0, 2, 1], options: [
      { text: 'β ⋆ id_F : G ∘ F ⇒ G′ ∘ F', why: 'The dot sits on the string G. The string F passes, and a string that passes stands for the identity transformation.' },
      { text: 'id_F ⋆ β : F ∘ G ⇒ F ∘ G′', why: 'Left in the picture is left in the formula. β sits on the left string, so it stands on the left of the star.' },
      { text: 'β : G ⇒ G′', why: 'This forgets the second string. At the bottom there are two strings, so the source is the composite G ∘ F.' }] },
    { ask: 'String diagram. Which old picture says the same?', strings: T('start G F\n[β: G -> G′] F\n[β′: G′ -> G″] F'), show: [1, 0, 2], options: [
      { old: [1, 3], why: 'Two dots on the left string: three functors from D to E, and one functor from C to D.' },
      { old: [3, 1], why: 'Here the two transformations sit between functors from C to D. That would be two dots on the right string.' },
      { old: [3, 3], why: 'This has four transformations. The string diagram has two dots.' }] },
    { ask: 'Formula: γ : G ∘ F ⇒ H. Which picture?', show: [2, 1, 0], options: [
      { strings: `${joined}\nstart G F\n[γ: G F -> H]`, why: 'Two strings arrive from below, one leaves. The area D between them ends at the dot.' },
      { strings: `${joined}\nstart H\n[γ: H -> G F]`, why: 'This is a transformation H ⇒ G ∘ F. It has the same strings, and it is upside down.' },
      { strings: 'functor F : D -> E\nfunctor G : C -> D\nfunctor H : C -> E\nstart F G\n[γ: F G -> H]', why: 'The two strings have changed places. This is a transformation F ∘ G ⇒ H.' }] },
    { ask: 'A string without any dot. Which natural transformation is it?', strings: 'functor F : C -> D\nstart F', show: [2, 0, 1], options: [
      { text: 'id_F : F ⇒ F', why: 'Everything that comes in at the bottom leaves at the top, unchanged. The dot of an identity need not be drawn.' },
      { text: 'id_C : C → C', why: 'The areas have not disappeared, but the string is what is read from the bottom up. Bottom and top are both F.' },
      { text: 'None, because there is no dot.', why: 'Every picture stands for a natural transformation. If nothing happens, it is the identity.' }] },
  ];

  /* ----- Build ----- */
  // Values: a number, an array (L), { some } / { none } (O), { pair: [x, y] } (P).
  const some = v => ({ some: v }), none = { none: true };
  const map = (f, v) => (Array.isArray(v) ? v.map(f) : v.pair ? { pair: v.pair.map(f) } : v.none ? none : some(f(v.some)));
  const lift = (f, depth) => (depth ? v => map(lift(f, depth - 1), v) : f);
  const show = (v, top = true) => (typeof v === 'number' ? String(v) : Array.isArray(v) ? `[${v.map(x => show(x)).join(', ')}]` : v.pair ? `(${v.pair.map(x => show(x)).join(', ')})`
    : v.none ? 'none' : top ? `some ${show(v.some, false)}` : `(some ${show(v.some, false)})`);
  const NAMES = { L: 'List', O: 'Option', P: 'Pair' };
  const type = strip => strip.reduceRight((t, s) => `${NAMES[s]} ${t.includes(' ') ? `(${t})` : t}`, 'ℕ');
  const WORLDS = {
    lists: { title: 'Containers', functors: { L: ['T', 'T'], O: ['T', 'T'], P: ['T', 'T'] }, start: ['L', 'L'],
      dots: {
        hd: { in: ['L'], out: ['O'], run: xs => (xs.length ? some(xs[0]) : none), says: 'the first entry, if any' },
        li: { in: ['O'], out: ['L'], run: m => (m.none ? [] : [m.some]), says: 'an option as a short list' },
        rev: { in: ['L'], out: ['L'], run: xs => [...xs].reverse(), says: 'reverse' },
        fl: { in: ['L', 'L'], out: ['L'], run: xss => xss.flat(), says: 'join the rows' },
        two: { in: ['P'], out: ['L'], run: p => p.pair, says: 'a pair as a list' },
      },
      tasks: [['L L', 'O'], ['P L', 'L'], ['O L', 'L'], ['L L L', 'L']] },
    regions: { title: 'Three categories', functors: { F: ['C', 'D'], 'F′': ['C', 'D'], G: ['D', 'E'], 'G′': ['D', 'E'], H: ['C', 'E'] }, start: ['G', 'F'],
      dots: { α: { in: ['F'], out: ['F′'], says: 'F ⇒ F′' }, β: { in: ['G'], out: ['G′'], says: 'G ⇒ G′' }, γ: { in: ['G', 'F'], out: ['H'], says: 'G ∘ F ⇒ H' } },
      tasks: [['G F', 'G′ F′'], ['G F', 'H'], ['F', 'F′']] },
  };
  function sample(strip) {
    const lens = [2, 3, 0, 1], opts = [1, 1, 0]; let l = 0, o = 0, n = 0;
    const go = i => {
      if (i === strip.length) return ++n;
      if (strip[i] === 'L') return Array.from({ length: lens[l++ % 4] }, () => go(i + 1));
      if (strip[i] === 'P') return { pair: [go(i + 1), go(i + 1)] };
      return opts[o++ % 3] ? some(go(i + 1)) : none;
    };
    return go(0);
  }
  // steps: { dot, at }, where `at` strings on the left pass. Refused steps give { error }.
  function tryStrip(world, strip) {
    const w = WORLDS[world];
    for (let i = strip.length - 1; i > 0; i--) {
      const [from] = w.functors[strip[i - 1]], [, to] = w.functors[strip[i]];
      if (from !== to) return { error: `${strip[i - 1]} starts in ${from}. But ${strip[i]}, the string on its right, ends in ${to}. The area between two strings has only one name, so these two functors cannot be composed.` };
    }
    return { ok: true };
  }
  function place(world, strip, dot, at) {
    const d = WORLDS[world].dots[dot], got = strip.slice(at, at + d.in.length);
    if (got.join(' ') !== d.in.join(' ')) return { error: `${dot} takes ${d.in.join(' and ')} from below. At this place the strip has ${got.length ? got.join(' and ') : 'nothing'}${got.length && got.length < d.in.length ? ' and then nothing more' : ''}.` };
    const layer = [...strip.slice(0, at), `[${dot}: ${d.in.join(' ')} -> ${d.out.join(' ')}]`, ...strip.slice(at + d.in.length)];
    return { strip: [...strip.slice(0, at), ...d.out, ...strip.slice(at + d.in.length)], line: layer.join(' '),
      formula: [...strip.slice(0, at).map(s => `id_${s}`), dot, ...strip.slice(at + d.in.length).map(s => `id_${s}`)].join(' ⋆ ') };
  }
  function run(world, start, steps) {
    const levels = [{ strip: start, value: world === 'lists' ? sample(start) : null }], lines = [], formulas = [];
    for (const { dot, at } of steps) {
      const now = levels.at(-1), r = place(world, now.strip, dot, at);
      if (r.error) return r;
      lines.push(r.line); formulas.push(r.formula);
      levels.push({ strip: r.strip, value: world === 'lists' ? lift(WORLDS.lists.dots[dot].run, at)(now.value) : null });
    }
    const decl = Object.entries(WORLDS[world].functors).map(([f, [a, b]]) => `functor ${f} : ${a} -> ${b}`).join('\n');
    return { levels, formulas, text: `${decl}\nstart ${start.join(' ')}\n${lines.join('\n')}` };
  }
  const formula = (start, fs) => (fs.length ? [...fs].reverse().map(f => (fs.length > 1 && f.includes('⋆') ? `(${f})` : f)).join(' · ') : start.map(s => `id_${s}`).join(' ⋆ '));

  return { strings, parts, oldSvg, mark, ROUNDS, WORLDS, show, type, sample, tryStrip, place, run, formula };
})();

(() => {
  if (!window.CatsUI) return;
  const L = window.CatsLogic2_1, { button, mount, register } = window.CatsUI, draw = t => window.CatsStrings.render(t);
  const sub = s => s.replace(/id_(\S′?)/g, 'id<sub>$1</sub>'), code = v => `<code>${v}</code>`;

  register('x2_1-twins', root => {
    let right = 2, left = 1, pick = 'D', mode = 'old';
    mount(root, () => {
      const p = L.parts(right, left), s = L.strings(right, left);
      const all = [...p.categories, ...p.functors, ...p.transformations];
      if (!all.includes(pick)) pick = 'D';
      const kind = p.categories.includes(pick) ? 0 : p.functors.includes(pick) ? 1 : 2;
      const ends = { F: 'C to D', G: 'D to E' }[pick[0]], n = pick.length, base = { α: 'F', β: 'G' }[pick[0]], pr = ['', '′', '″'];
      const text = [
        `<b>${pick} is a category.</b> Old: a point (dimension 0). New: an area (dimension 2).`,
        `<b>${pick} is a functor from ${ends}.</b> Old: a line, <i>joining</i> the two points (dimension 1). New: also a line, the common <i>border</i> of the two areas (dimension 1).`,
        base ? `<b>${pick} is a natural transformation from ${base}${pr[n - 1]} to ${base}${pr[n]}.</b> Old: the surface between two arrows (dimension 2). New: a point on the border, where ${base}${pr[n - 1]} stops and ${base}${pr[n]} starts (dimension 0).` : '',
      ][kind];
      const count = (n, one, many = one + 's') => `${n} ${n === 1 ? one : many}`;
      const group = (label, xs) => (xs.length ? `<div class="bar"><span>${label}:</span>${xs.map(x => button(x, x === pick, `data-act="pick:${x}"`)).join('')}</div>` : '');
      return `<h4>The same situation twice</h4>
<p>Choose a part and find it in both pictures. Both are read from right to left and from the bottom up.</p>
<div class="bar"><span>Functors from C to D:</span>${[1, 2, 3].map(k => button(k, k === right, `data-act="right:${k}"`)).join('')}</div>
<div class="bar"><span>Functors from D to E:</span>${[0, 1, 2, 3].map(k => button(k, k === left, `data-act="left:${k}"`)).join('')}</div>
<div class="cols"><div><div class="bar">${button('Old picture', mode === 'old', 'data-act="mode:old"')}${button('Lay the new one over it', mode === 'both', 'data-act="mode:both"')}</div>${L.oldSvg(right, left, { mode, pick })}</div>
<div><p><b>String diagram</b></p>${L.mark(draw(s.text), s, pick)}</div></div>
${group('Categories', p.categories)}${group('Functors', p.functors)}${group('Transformations', p.transformations)}
<div aria-live="polite"><p>${text}</p><p>Old picture: ${count(p.categories.length, 'point')}, ${count(p.functors.length, 'line')}, ${count(p.transformations.length, 'surface')}. New picture: ${count(p.categories.length, 'area')}, ${count(p.functors.length, 'piece', 'pieces')} of string, ${count(p.transformations.length, 'dot')}.</p></div>`;
    }, d => {
      if (!d.act) return false;
      const [k, v] = d.act.split(':');
      if (k === 'pick') pick = v; else if (k === 'mode') mode = v; else if (k === 'right') right = +v; else left = +v;
    });
  });

  register('x2_1-translate', root => {
    let i = 0, tried = [], score = 0, done = false;
    const picture = q => (q.strings ? draw(q.strings) : q.old ? L.oldSvg(...q.old) : '');
    mount(root, () => {
      const N = L.ROUNDS.length;
      if (done) return `<h4>Translate</h4><p aria-live="polite">You found ${score} of ${N} at the first try.${score < N ? ' Go through the others again, and say each picture aloud: from right to left, from the bottom up.' : ''}</p><div class="bar">${button('Start again', null, 'data-act="reset"')}</div>`;
      const q = L.ROUNDS[i], solved = tried.includes(0);
      return `<h4>Translate (${i + 1} of ${N})</h4><p>${q.ask}</p>${q.strings || q.old ? `<div>${picture(q)}</div>` : ''}
<div class="cols" style="grid-template-columns:repeat(auto-fit,minmax(9.5rem,1fr))">${q.show.map((o, n) => {
        const opt = q.options[o], was = tried.includes(o);
        return `<div>${button(opt.text ? sub(opt.text) : `This one (${'abc'[n]})`, was, `data-act="try:${o}" style="width:100%"${solved || was ? ' disabled' : ''}`)}${opt.text ? '' : picture(opt)}${was ? `<p>${o === 0 ? '<span class="ok">✓ Yes.</span>' : '<span class="no">✗ No.</span>'} ${opt.why}</p>` : ''}</div>`;
      }).join('')}</div>
<div class="bar" aria-live="polite">${solved ? button(i + 1 < N ? 'Next' : 'See result', null, 'data-act="next"') : tried.length ? '<span>Try another one.</span>' : ''}</div>`;
    }, d => {
      if (!d.act) return false;
      if (d.act === 'reset') { i = score = 0; tried = []; done = false; }
      else if (d.act === 'next') { tried = []; if (++i === L.ROUNDS.length) { done = true; i = 0; } }
      else { const o = +d.act.slice(4); if (o === 0 && !tried.length) score++; tried.push(o); }
    });
  });

  register('x2_1-build', root => {
    let world = 'lists', start, steps, at, note;
    const solved = new Set(), MAX = { strings: 3, layers: 5 };
    const reset = () => { start = [...L.WORLDS[world].start]; steps = []; at = 0; note = ''; };
    reset();
    mount(root, () => {
      const w = L.WORLDS[world], r = L.run(world, start, steps), top = r.levels.at(-1), lists = world === 'lists';
      const from = start.join(' '), to = top.strip.join(' '), key = `${from}>${to}`;
      if (w.tasks.some(t => t.join('>') === key)) solved.add(key);
      at = Math.min(at, top.strip.length - 1);
      const rows = (lists ? [...r.levels] : []).map((l, i) => `<tr><td>${i === 0 ? 'bottom' : `after ${steps[i - 1].dot}`}</td><td>${l.strip.join(' ')}</td><td>${code(L.type(l.strip))}</td><td>${code(L.show(l.value))}</td></tr>`).reverse().join('');
      return `<h4>Build a picture</h4>
<p>${lists ? 'All strings are containers: L = List, O = Option, P = pair.' : 'F, F′ go from C to D; G, G′ from D to E; H from C to E.'} Start with a strip, then put dots on top. What does not fit is refused, with the reason.</p>
<div class="bar">${Object.entries(L.WORLDS).map(([k, v]) => button(v.title, k === world, `data-act="world:${k}"`)).join('')}</div>
<div class="bar"><span>Bottom strip, add on the left:</span>${Object.keys(w.functors).map(f => button(f, null, `data-act="add:${f}"${steps.length ? ' disabled' : ''}`)).join('')}${button('Remove the leftmost', null, `data-act="drop"${steps.length || start.length < 2 ? ' disabled' : ''}`)}</div>
<div>${draw(r.text)}</div>
<div class="bar"><span>Place, counted from the left:</span>${top.strip.map((s, i) => button(`${i + 1}: ${s}`, i === at, `data-act="at:${i}"`)).join('')}</div>
<div class="bar"><span>Put a dot there:</span>${Object.entries(w.dots).map(([n, d]) => button(`${n} <small>(${d.in.join(' ')} → ${d.out.join(' ')})</small>`, null, `data-act="dot:${n}" title="${d.says}"`)).join('')}</div>
<div class="bar">${button('Take off the top dot', null, `data-act="undo"${steps.length ? '' : ' disabled'}`)}${button('Start again', null, 'data-act="again"')}</div>
<div aria-live="polite">${note ? `<p><span class="no">✗ Does not fit.</span> ${note}</p>` : ''}<p><b>Meaning:</b> one natural transformation from ${from} to ${to}: ${sub(L.formula(start, r.formulas))}</p></div>
${lists ? `<div class="table"><table><tr><th>Level</th><th>Strip</th><th>Type</th><th>A value</th></tr>${rows}</table></div><p>${Object.entries(w.dots).map(([n, d]) => `<b>${n}</b>: ${d.says}`).join('; ')}.</p>` : ''}
<ul class="checks">${w.tasks.map(([a, b]) => { const ok = solved.has(`${a}>${b}`); return `<li>${ok ? '<span class="ok">✓</span>' : '○'} Build a picture from ${a} to ${b}.</li>`; }).join('')}</ul>`;
    }, d => {
      if (!d.act) return false;
      const [k, v] = d.act.split(':'), strip = () => L.run(world, start, steps).levels.at(-1).strip;
      note = '';
      if (k === 'world') { world = v; reset(); }
      else if (k === 'add') {
        const next = [v, ...start], ok = L.tryStrip(world, next);
        if (ok.error) note = ok.error; else if (next.length > MAX.strings) note = `The picture has room for ${MAX.strings} strings at the bottom.`; else start = next;
      } else if (k === 'drop') start = start.slice(1);
      else if (k === 'at') at = +v;
      else if (k === 'dot') {
        const res = L.place(world, strip(), v, at);
        if (res.error) note = res.error; else if (steps.length >= MAX.layers) note = `The picture has room for ${MAX.layers} layers. Take one off first.`; else steps.push({ dot: v, at });
      } else if (k === 'undo') steps.pop();
      else reset();
    });
  });
})();
