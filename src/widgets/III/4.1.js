// Lecture III 4.1: monad algebras, part 2. Pure logic first, tested in test/III/4.1.test.mjs.
window.CatsLogicIII4_1 = (() => {
  /* ---- Shift and lift: the component of a dot with strings on both sides ---- */
  // A value of O is null or { some: x }, a value of L is an array.
  const FUNCTORS = { L: { name: 'List', map: (f, v) => v.map(f) }, O: { name: 'Option', map: (f, v) => (v ? { some: f(v.some) } : v) } };
  const DOTS = {
    hd: { in: ['L'], out: ['O'], code: 'first', about: 'first entry of a list, if there is one', run: xs => (xs.length ? { some: xs[0] } : null) },
    fl: { in: ['L', 'L'], out: ['L'], code: 'listM.μ', about: 'join a list of lists; the μ of the list monad', run: xss => xss.flat() },
    wr: { in: [], out: ['L'], code: 'listM.η', about: 'wrap a value in a list; the η of the list monad', run: x => [x] },
  };
  const MAX = 2;
  // The strings in the order in which we ask for them: from the dot outwards on the left, from a inwards on the right, taking turns.
  const order = (left, right) => {
    const l = left.map((_, i) => ({ side: 'left', i })).reverse(), r = right.map((_, i) => ({ side: 'right', i })).reverse(), out = [];
    while (l.length || r.length) { if (l.length) out.push(l.shift()); if (r.length) out.push(r.shift()); }
    return out;
  };
  // What is known after the first n strings have been read: the place of the dot, and the functors round it.
  const read = (left, right, n) => {
    const done = order(left, right).slice(0, n);
    return { place: right.filter((_, i) => done.some(d => d.side === 'right' && d.i === i)), lifts: left.filter((_, i) => done.some(d => d.side === 'left' && d.i === i)) };
  };
  const formula = (dot, { place, lifts }) => `${lifts.map(f => f + '(').join('')}${dot}<sub>${[...place, 'a'].join(' ')}</sub>${')'.repeat(lifts.length)}`;
  const type = strip => strip.reduceRight((t, f) => `${FUNCTORS[f].name} ${t.includes(' ') ? `(${t})` : t}`, 'Nat');
  const code = (dot, { place, lifts }) => {
    const t = type(place), at = `${DOTS[dot].code}.app ${t.includes(' ') ? `(${t})` : t}`;
    return lifts.reduceRight((c, f) => `${FUNCTORS[f].name}.map (${c})`, at);
  };
  const strips = (left, dot, right) => ({ from: [...left, ...DOTS[dot].in, ...right], to: [...left, ...DOTS[dot].out, ...right] });
  const picture = (left, dot, right) => {
    const d = DOTS[dot], row = [...left, `[${dot}: ${d.in.join(' ')} -> ${d.out.join(' ')}]`, ...right, 'a'];
    return `functor L : C -> C\nfunctor O : C -> C\nfunctor a : ∗ -> C\nstart ${[...left, ...d.in, ...right, 'a'].join(' ')}\n${row.join(' ')}`;
  };
  const sample = strip => {
    let n = 0, lists = 0, options = 0;
    const make = (s, depth) => {
      if (!s.length) return ++n;
      const [f, ...rest] = s;
      if (f === 'O') return ++options % 3 === 0 ? null : { some: make(rest, depth + 1) };
      return ++lists % 5 === 0 ? [] : Array.from({ length: depth < 2 ? 2 : 1 + (lists % 2) }, () => make(rest, depth + 1));
    };
    return make(strip, 0);
  };
  const run = (left, dot, value) => {
    let runs = 0;
    const go = (fs, v) => (fs.length ? FUNCTORS[fs[0]].map(x => go(fs.slice(1), x), v) : (runs++, DOTS[dot].run(v)));
    return { value: go(left, value), runs };
  };
  const show = (strip, v) => {
    if (!strip.length) return String(v);
    const [f, ...rest] = strip;
    if (f === 'L') return `[${v.map(x => show(rest, x)).join(', ')}]`;
    if (!v) return 'none';
    const s = show(rest, v.some);
    return `some ${s.startsWith('some') ? `(${s})` : s}`;
  };

  /* ---- One statement in three languages ---- */
  const F = 'functor T : C -> C\nfunctor a : ∗ -> C\nfunctor b : ∗ -> C\n';
  const J = (id, name, pic, eq, prog, says) => ({ id, name, pic: F + pic, eq, prog, says });
  const STATEMENTS = [
    J('unit', 'the first law of an algebra', 'start a\n[η: -> T] a\n[σ: T a -> a]\n= x\nstart a', 'σ ∘ η<sub>a</sub> = id<sub>a</sub>', 'sum [x] = x', 'wrap one value, evaluate: the value comes back'),
    J('mult', 'the second law of an algebra', 'start T T a\n[μ: T T -> T] a\n[σ: T a -> a]\n= x\nstart T T a\nT [σ: T a -> a]\n[σ: T a -> a]', 'σ ∘ μ<sub>a</sub> = σ ∘ T(σ)', 'sum (join xss) = sum (map sum xss)', 'flatten and evaluate, or evaluate inside and then outside'),
    J('assoc', 'associativity of the monad', 'start T T T a\n[μ: T T -> T] T a\n[μ: T T -> T] a\n= x\nstart T T T a\nT [μ: T T -> T] a\n[μ: T T -> T] a', 'μ<sub>a</sub> ∘ μ<sub>Ta</sub> = μ<sub>a</sub> ∘ T(μ<sub>a</sub>)', 'join (join xsss) = join (map join xsss)', 'flatten three layers, starting outside or inside'),
    J('whole', 'the unit law of the monad with η outside', 'start T a\n[η: -> T] T a\n[μ: T T -> T] a\n= x\nstart T a', 'μ<sub>a</sub> ∘ η<sub>Ta</sub> = id<sub>Ta</sub>', 'join [xs] = xs', 'wrap the whole expression, flatten: nothing has changed'),
    J('inside', 'the unit law of the monad with η inside', 'start T a\nT [η: -> T] a\n[μ: T T -> T] a\n= x\nstart T a', 'μ<sub>a</sub> ∘ T(η<sub>a</sub>) = id<sub>Ta</sub>', 'join (map wrap xs) = xs', 'wrap every entry, flatten: nothing has changed'),
    J('hom', 'the condition for an arrow of algebras', 'start T a\n[σ: T a -> a]\n[f: a -> b]\n= x\nstart T a\nT [f: a -> b]\n[λ: T b -> b]', 'f ∘ σ = λ ∘ T(f)', 'f (sum xs) = product (map f xs)', 'evaluate and translate, or translate the leaves and evaluate with the other evaluator'),
    J('etanat', 'naturality of η at the arrow σ', 'start T a\n[η: -> T] T a\nT [σ: T a -> a]\n= x\nstart T a\n[σ: T a -> a]\n[η: -> T] a', 'T(σ) ∘ η<sub>Ta</sub> = η<sub>a</sub> ∘ σ', 'map sum [xs] = [sum xs]', 'wrap and evaluate inside, or evaluate and wrap. It holds for every σ, fair or not'),
    J('munat', 'naturality of μ at the arrow σ', 'start T T T a\n[μ: T T -> T] T a\nT [σ: T a -> a]\n= x\nstart T T T a\nT T [σ: T a -> a]\n[μ: T T -> T] a', 'T(σ) ∘ μ<sub>Ta</sub> = μ<sub>a</sub> ∘ T(T(σ))', 'map sum (join xsss) = join (map (map sum) xsss)', 'flatten the outer layers and evaluate the innermost, in either order. It holds for every σ'),
  ];
  const LANGS = { pic: 'picture', eq: 'arrows', prog: 'program' };
  // The wrong answers are the statements that are easiest to mistake for this one.
  const NEAR = { unit: ['whole', 'etanat'], mult: ['assoc', 'munat'], assoc: ['mult', 'munat'], whole: ['inside', 'unit'], inside: ['whole', 'etanat'], hom: ['mult', 'etanat'], etanat: ['whole', 'unit'], munat: ['mult', 'assoc'] };
  const choices = id => { const i = STATEMENTS.findIndex(s => s.id === id), c = [id, ...NEAR[id]]; return c.map((_, k) => c[(k + i) % 3]); };

  /* ---- The sixteen evaluators on a lamp ---- */
  // T a = a × {stay, press}. An evaluator is [onStay, offStay, onPress, offPress]; true means "on".
  const bit = [true, false];
  const evalT = (t, x, press) => t[(press ? 2 : 0) + (x ? 0 : 1)];
  const unitRows = t => bit.map(x => ({ x, got: evalT(t, x, false), ok: evalT(t, x, false) === x }));
  const multRows = t => bit.flatMap(x => [false, true].flatMap(i => [false, true].map(j => {
    const mid = evalT(t, x, i), flat = evalT(t, x, i !== j), inside = evalT(t, mid, j);
    return { x, i, j, mid, flat, inside, ok: flat === inside };
  })));
  const kind = t => (unitRows(t).every(r => r.ok) ? 1 : 0) + (multRows(t).every(r => r.ok) ? 2 : 0);
  const ALL = Array.from({ length: 16 }, (_, n) => [8, 4, 2, 1].map(b => !!(n & b)));
  const KINDS = [
    { name: 'no law', sign: '–' }, { name: 'only the first law', sign: '1' }, { name: 'only the second law', sign: '2' }, { name: 'both laws', sign: '1 2' }];
  const story = t => {
    const k = kind(t), press = [t[2], t[3]].join();
    if (k === 3) return press === 'true,false' ? 'The switch is broken: a press changes nothing. Dull, and fair. Two presses that cancel do the same as two presses that do nothing.' : 'An ordinary switch. Two presses really cancel, so it agrees with μ.';
    if (k === 1) return `“Stay” means stay, so a wrapped value is safe. But every press leads to “${t[2] ? 'on' : 'off'}”, and so do two presses. μ says that two presses cancel. This evaluator cannot be fair to that.`;
    if (k === 2) return `The answer is always “${t[0] ? 'on' : 'off'}”. Both routes end there, so they agree. But the evaluator forgets the lamp that it was given.`;
    return 'Look at the rows marked in red. One such row is enough to refute a law.';
  };
  return { FUNCTORS, DOTS, MAX, order, read, formula, type, code, strips, picture, sample, run, show, STATEMENTS, LANGS, NEAR, choices, evalT, unitRows, multRows, kind, ALL, KINDS, story };
})();

(() => {
  if (!window.CatsUI) return;
  const L = window.CatsLogicIII4_1, { button, mount, verdict, register } = window.CatsUI;
  const draw = pic => window.CatsStrings.render(pic);

  register('x4_1-peel', root => {
    let left = ['L'], dot = 'hd', right = ['O'], n = 0, said = '';
    const restart = () => { n = 0; said = ''; };
    mount(root, () => {
      const todo = L.order(left, right), now = todo[n], r = L.read(left, right, n), d = L.DOTS[dot], full = left.length + right.length >= 3;
      const pos = now && (now.side === 'left' ? now.i + 1 : left.length + d.in.length + now.i + 1), name = now && (now.side === 'left' ? left : right)[now.i];
      const { from, to } = L.strips(left, dot, right);
      let end = '';
      if (!now) {
        const v = L.sample(from), out = L.run(left, dot, v);
        end = `<div class="table"><table><tr><th>component</th><td><b>${L.formula(dot, r)}</b></td></tr>
<tr><th>in Lean</th><td><code>${L.code(dot, r)}</code></td></tr>
<tr><th>type</th><td><code>${L.type(from)} → ${L.type(to)}</code></td></tr>
<tr><th>takes</th><td><code>${L.show(from, v)}</code></td></tr><tr><th>gives</th><td><code>${L.show(to, out.value)}</code></td></tr>
<tr><th>${dot} runs</th><td>${out.runs === 1 ? 'once' : out.runs + ' times'} on this value</td></tr></table></div>
<p>${left.length ? `Every string on the left has become a <code>map</code>.` : 'There is no string on the left, so there is no <code>map</code>, and the dot runs once.'} ${right.length ? 'Every string on the right has become a part of the type at which the dot is used.' : 'There is no string on the right, so the dot is used at a itself.'}</p>`;
      }
      return `<h4>From the picture to the component</h4>
<p>Choose a dot and put strings beside it. Then read off the component at a, one string at a time.</p>
<div class="bar">${Object.keys(L.DOTS).map(k => button(k, k === dot, `data-act="dot:${k}"`)).join('')}<span>${d.about}</span></div>
<div class="bar">${['L', 'O'].map(f => button(`${f} on the left`, null, `data-act="left:${f}"${full || left.length >= L.MAX ? ' disabled' : ''}`)).join('')}${['L', 'O'].map(f => button(`${f} on the right`, null, `data-act="right:${f}"${full || right.length >= L.MAX ? ' disabled' : ''}`)).join('')}${button('remove all strings', null, `data-act="clear"${left.length + right.length ? '' : ' disabled'}`)}</div>
<div style="display:grid;justify-content:center;grid-template-columns:minmax(0,22rem)">${draw(L.picture(left, dot, right))}</div>
<div aria-live="polite"><p>Read so far: <b>${L.formula(dot, r)}</b></p>${said ? `<p>${said}</p>` : ''}
${now ? `<p>Now look at string number ${pos} from the left at the bottom. It is ${name === 'O' ? 'an' : 'a'} <b>${name}</b>. What does it do to the arrow?</p>` : end}</div>
<div class="bar">${now ? button('It shifts the place', null, 'data-act="say:right"') + button('It lifts the arrow', null, 'data-act="say:left"') + button('It is applied to the result', null, 'data-act="say:none"') : button('Read it again', null, 'data-act="again"')}</div>`;
    }, e => {
      const [a, v] = e.act.split(':');
      if (a === 'say') {
        const now = L.order(left, right)[n], f = (now.side === 'left' ? left : right)[now.i];
        if (v === now.side) { n++; said = `<span class="ok">✓</span> ${v === 'left' ? `${f} stands on the left of the dot, so it is outside. It lifts: put ${f}( … ) round the arrow.` : `${f} stands on the right of the dot, so it is inside the place. It shifts: put ${f} before the index.`}`; }
        else said = `<span class="no">✗</span> ${v === 'none' ? 'A functor is not one more step after the arrow. Either it is part of the object at which the arrow is taken, or the arrow is sent through it.' : `On which side of the dot is it? This ${f} is on the ${now.side}. ${now.side === 'left' ? 'Left means outside. The dot has to work inside this container.' : 'Right means inside. The dot does not open this container, it only works on things that contain it.'}`}`;
        return;
      }
      restart();
      if (a === 'dot') dot = v;
      else if (a === 'left') left = [v, ...left];
      else if (a === 'right') right = [...right, v];
      else if (a === 'clear') left = right = [];
    });
  });

  register('x4_1-juggle', root => {
    let i = 0, from = 'pic', to = 'eq', said = null, solved = new Set();
    const by = id => L.STATEMENTS.find(s => s.id === id);
    const form = (s, l) => (l === 'pic' ? `<div style="width:min(100%,24rem);margin:auto">${draw(s.pic.replace('= x', '= '))}</div>` : l === 'eq' ? `<span style="font:italic 1.1rem var(--serif)">${s.eq}</span>` : `<code>${s.prog}</code>`);
    mount(root, () => {
      const s = L.STATEMENTS[i], ok = said === s.id, wrong = said && !ok && by(said);
      const pick = (l, act, other) => Object.entries(L.LANGS).map(([k, n]) => button(n, k === l, `data-act="${act}:${k}"${k === other ? ' disabled' : ''}`)).join('');
      return `<h4>Juggle the three languages</h4>
<p>You see one statement in one language. Find the same statement in another. In the programs, T is the list functor, σ is <code>sum</code> and λ is <code>product</code>.</p>
<div class="bar"><span>I see the</span>${pick(from, 'from', to)}</div><div class="bar"><span>I look for the</span>${pick(to, 'to', from)}</div>
<p><b>Statement ${i + 1} of ${L.STATEMENTS.length}</b></p><div style="text-align:center;margin:.6rem 0">${form(s, from)}</div>
<div style="display:grid;gap:.5rem" role="group" aria-label="Possible answers">${L.choices(s.id).map(c => `<button data-act="say:${c}" aria-pressed="${said === c}" style="${said === c && to === 'pic' ? 'background:var(--panel);color:var(--ink);border:2px solid var(--ink)' : ''}">${form(by(c), to)}</button>`).join('')}</div>
<div aria-live="polite">${ok ? `<p><span class="ok">✓ Yes.</span> This is <b>${s.name}</b>: ${s.says}.</p><div class="table"><table><tr><th>arrows</th><td>${s.eq}</td></tr><tr><th>program</th><td><code>${s.prog}</code></td></tr></table></div>` : wrong ? `<p><span class="no">✗ No.</span> That is <b>${wrong.name}</b>: ${wrong.says}. Compare which strings stand beside each dot.</p>` : '<p>Choose one of the three.</p>'}</div>
<div class="bar">${button('Previous', null, `data-act="go:-1"`)}${button('Next', null, `data-act="go:1"`)}<span>${solved.size ? `Found: ${solved.size} translation${solved.size === 1 ? '' : 's'}.` : ''}</span></div>`;
    }, e => {
      const [a, v] = e.act.split(':');
      if (a === 'say') { said = v; if (v === L.STATEMENTS[i].id) solved.add([i, from, to].join()); return; }
      said = null;
      if (a === 'go') i = (i + +v + L.STATEMENTS.length) % L.STATEMENTS.length;
      else if (a === 'from') from = v;
      else to = v;
    });
  });

  register('x4_1-sixteen', root => {
    let t = [true, false, false, true], seen = new Set();
    const on = x => (x ? 'on' : 'off'), key = u => u.map(Number).join(''), pend = p => (p ? 'press' : 'stay');
    mount(root, () => {
      seen.add(key(t));
      const k = L.kind(t), us = L.unitRows(t), ms = L.multRows(t);
      const count = j => L.ALL.filter(u => L.kind(u) === j), found = j => count(j).filter(u => seen.has(key(u))).length;
      const cell = (i, text) => `<td><button data-act="flip:${i}" style="width:auto;padding:0 .7rem" aria-label="${text}: ${on(t[i])}. Change it">${on(t[i])}</button></td>`;
      return `<h4>Sixteen evaluators for one lamp</h4>
<p>An expression is a lamp and a pending instruction, “stay” or “press”. You are σ: decide what each of the four expressions evaluates to. Click a value to change it.</p>
<div class="table"><table class="grid-table"><tr><th>σ</th><th scope="col">stay</th><th scope="col">press</th></tr><tr><th scope="row">lamp on</th>${cell(0, 'on, stay')}${cell(2, 'on, press')}</tr><tr><th scope="row">lamp off</th>${cell(1, 'off, stay')}${cell(3, 'off, press')}</tr></table></div>
<div aria-live="polite"><ul class="checks"><li>${verdict(us.every(r => r.ok), `<b>First law.</b> ${us.map(r => `(${on(r.x)}, stay) ↦ ${on(r.got)}`).join('; ')}.`)}</li>
<li>${verdict(ms.every(r => r.ok), `<b>Second law.</b> ${ms.filter(r => r.ok).length} of 8 expressions with two layers agree.`)}</li></ul>
<div class="table"><table><tr><th>two layers</th><th>flatten, then σ</th><th>σ inside, then σ</th></tr>${ms.map(r => `<tr><td>((${on(r.x)}, ${pend(r.i)}), ${pend(r.j)})</td><td class="${r.ok ? '' : 'clash'}">(${on(r.x)}, ${pend(r.i !== r.j)}) ↦ ${on(r.flat)}</td><td class="${r.ok ? '' : 'clash'}">(${on(r.mid)}, ${pend(r.j)}) ↦ ${on(r.inside)}</td></tr>`).join('')}</table></div>
<p><b>This evaluator obeys ${L.KINDS[k].name}.</b> ${L.story(t)}</p></div>
<p>Your search so far:</p><div class="table"><table><tr>${[3, 1, 2, 0].map(j => `<th>${L.KINDS[j].name}</th>`).join('')}</tr><tr>${[3, 1, 2, 0].map(j => `<td class="${j === k ? 'hot' : ''}">${found(j)} of ${count(j).length} found</td>`).join('')}</tr></table></div>
<div class="bar">${button('Show me one that I have not seen', null, `data-act="new"${seen.size === 16 ? ' disabled' : ''}`)}${seen.size === 16 ? '<span>You have seen all sixteen.</span>' : ''}</div>`;
    }, e => {
      const [a, v] = e.act.split(':');
      if (a === 'flip') t = t.map((x, i) => (i === +v ? !x : x));
      else t = [1, 2, 3, 0].flatMap(j => L.ALL.filter(u => L.kind(u) === j)).find(u => !seen.has(key(u))) ?? t;
    });
  });
})();
