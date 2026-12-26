// Lecture III 7.1. CatsLogic7_1 is pure and tested in test/III/7.1.test.mjs; the rest draws it.
window.CatsLogic7_1 = (() => {
  /* ---------- Implement w from the types ---------- */
  // hRight: h goes from a′ to a. jRight: j goes from b to b′. Every piece has a source and a target.
  const pieces = (hRight, jRight) => [
    { name: 'F h', from: hRight ? 'F a′' : 'F a', to: hRight ? 'F a' : 'F a′' },
    { name: 'v', from: 'F a', to: 'G b' },
    { name: 'G j', from: jRight ? 'G b' : 'G b′', to: jRight ? 'G b′' : 'G b' },
    { name: 'G h', from: hRight ? 'G a′' : 'G a', to: hRight ? 'G a' : 'G a′' },
    { name: 'F j', from: jRight ? 'F b' : 'F b′', to: jRight ? 'F b′' : 'F b' },
  ];
  const START = 'F a′', GOAL = 'G b′';
  const walk = (hRight, jRight, path) => path.reduce((at, n) => pieces(hRight, jRight).find(p => p.name === n).to, START);
  const possible = (hRight, jRight, at) => pieces(hRight, jRight).filter(p => p.from === at).map(p => p.name);

  /* ---------- Photos and albums ---------- */
  const functions = (n, m) => (n === 0 ? [[]] : functions(n - 1, m).flatMap(f => Array.from({ length: m }, (_, i) => [...f, i])));
  const after = (g, f) => f.map(i => g[i]);
  const FA = ['1', '2'], FB = ['1', '2', '3'], GA = ['Sea', 'Hill', 'Food'], GB = ['Trip', 'Home'];
  const Fh = [0, 1], Gh = [0, 0, 1];
  const ways = (ta, tb) => { const left = after(Gh, ta), right = after(tb, Fh); return { left, right, ok: left.join() === right.join() }; };
  const allA = functions(2, 3), allB = functions(3, 2);
  const fitting = allA.flatMap(ta => allB.filter(tb => ways(ta, tb).ok).map(tb => [ta, tb]));

  /* ---------- Integrate against a weight ---------- */
  // phone → cloud ← laptop. F: photos on each device, and where an upload puts them.
  const PLACES = ['phone', 'laptop', 'cloud'];
  const F = { phone: ['1', '2'], laptop: ['x', 'y', 'z'], cloud: ['A', 'B', 'C', 'D'] };
  const UP = { phone: { 1: 'A', 2: 'B' }, laptop: { x: 'A', y: 'C', z: 'D' } };
  // A weight is a functor: a list of elements at each place, and where the arrow from p sends them.
  const hom = (on, a) => {
    const W = { phone: [], laptop: [], cloud: [] }, up = { phone: {}, laptop: {} };
    W[a].push('id');
    if (a !== 'cloud' && on[a]) { W.cloud.push('up'); up[a].id = 'up'; }
    return { W, up };
  };
  const copies = (U, names) => ({ W: Object.fromEntries(PLACES.map(p => [p, names.flatMap(n => U.W[p].map(e => `${n}:${e}`))])),
    up: Object.fromEntries(['phone', 'laptop'].map(p => [p, Object.fromEntries(names.flatMap(n => Object.entries(U.up[p]).map(([e, t]) => [`${n}:${e}`, `${n}:${t}`])))])) });
  const sum = (U, V) => ({ W: Object.fromEntries(PLACES.map(p => [p, [...U.W[p], ...V.W[p]]])), up: { phone: { ...U.up.phone, ...V.up.phone }, laptop: { ...U.up.laptop, ...V.up.laptop } } });
  const point = on => ({ W: { phone: ['∗'], laptop: ['∗'], cloud: ['∗'] }, up: { phone: on.phone ? { '∗': '∗' } : {}, laptop: on.laptop ? { '∗': '∗' } : {} } });
  const WEIGHTS = {
    phone: { name: 'C(phone, x)', make: on => hom(on, 'phone') },
    laptop: { name: 'C(laptop, x)', make: on => hom(on, 'laptop') },
    cloud: { name: 'C(cloud, x)', make: on => hom(on, 'cloud') },
    sum: { name: 'C(phone, x) + C(laptop, x)', make: on => sum(copies(hom(on, 'phone'), ['p']), copies(hom(on, 'laptop'), ['l'])) },
    three: { name: '{r, s, t} × C(phone, x)', make: on => copies(hom(on, 'phone'), ['r', 's', 't']) },
    one: { name: '{∗}', make: point },
  };
  const integrate = (weight, on) => {
    const { W, up } = WEIGHTS[weight].make(on);
    const entries = Object.fromEntries(PLACES.map(p => [p, functions(W[p].length, F[p].length).map(f => Object.fromEntries(W[p].map((w, i) => [w, F[p][f[i]]])))]));
    const all = entries.phone.flatMap(a => entries.laptop.flatMap(b => entries.cloud.map(c => ({ phone: a, laptop: b, cloud: c }))));
    // naturality for the two uploads: move the weight and then look up, or look up and then upload the photo
    const ok = t => ['phone', 'laptop'].every(p => !on[p] || W[p].every(w => t.cloud[up[p][w]] === UP[p][t[p][w]]));
    return { W, sizes: PLACES.map(p => entries[p].length), all: all.length, end: all.filter(ok) };
  };

  return { pieces, START, GOAL, walk, possible, functions, FA, FB, GA, GB, Fh, Gh, ways, allA, allB, fitting, PLACES, F, UP, WEIGHTS, integrate };
})();

(() => {
  if (!window.CatsUI) return;
  const L = window.CatsLogic7_1, { verdict, button, drawSets, mount, register } = window.CatsUI;

  register('x7_1-lift', root => {
    let hRight = true, jRight = true, path = [], said = '';
    const VALUE = { 'F a′': '["cat", "tree"]', 'F a': '[3, 4]', 'G b': 'some 3', 'G b′': 'some false' };
    mount(root, () => {
      const at = L.walk(hRight, jRight, path), can = L.possible(hRight, jRight, at), done = at === L.GOAL, right = hRight && jRight;
      const all = L.pieces(hRight, jRight);
      let node = L.START;
      const line = [`<b>${node}</b>`, ...path.map(n => { node = all.find(p => p.name === n).to; return `—${n}→ <b>${node}</b>`; })].join(' ');
      const formula = path.length ? [...path].reverse().join(' ∘ ') : 'nothing yet';
      const status = done ? verdict(true, `Finished: w = ${formula}. It goes from F a′ to G b′. There was no other choice at any step.`)
        : can.length ? `You hold an element of <b>${at}</b>, and you need one of <b>G b′</b>. What can you do with it?`
        : verdict(false, `Stuck at ${at}: no piece starts here. ${!hRight && at === 'F a′' ? 'h goes from a to a′, so F h <b>ends</b> in F a′. It should start there.' : 'j goes from b′ to b, so G j <b>ends</b> in G b. It should start there.'}`);
      return `<h4>Build w from the types</h4>
<p>Given are h, j and v. Somebody hands you an element of F a′. Click a piece to apply it to what you hold.</p>
<div class="bar"><b>h</b> ${button('a′ → a', hRight, 'data-act="h:1"')}${button('a → a′', !hRight, 'data-act="h:0"')} <b>j</b> ${button('b → b′', jRight, 'data-act="j:1"')}${button('b′ → b', !jRight, 'data-act="j:0"')}</div>
<div class="bar"><b>Pieces</b> ${all.map(p => button(`${p.name} : ${p.from} → ${p.to}`, null, `data-act="use:${p.name}"`)).join('')}${button('Start again', null, 'data-act="reset"')}</div>
<p>${line}</p>
${right ? `<p>With F = List, G = Option, h = length, v = first entry, j = “is it even?”, you hold <code>${VALUE[at]}</code>.</p>` : ''}
<ul class="checks" aria-live="polite">${said ? `<li>${verdict(false, said)}</li>` : ''}<li>${status}</li><li>So far: ${formula}. (The piece used first stands on the right.)</li></ul>`;
    }, e => {
      const [k, v] = (e.act ?? '').split(':'); said = '';
      if (k === 'h') { hRight = v === '1'; path = []; } else if (k === 'j') { jRight = v === '1'; path = []; } else if (k === 'reset') path = [];
      else if (k === 'use') {
        const at = L.walk(hRight, jRight, path), p = L.pieces(hRight, jRight).find(q => q.name === v);
        if (p.from === at) path = [...path, v]; else said = `${v} wants an element of ${p.from}, and you hold one of ${at}.`;
      } else return false;
    });
  });

  register('x7_1-square', root => {
    let ta = [0, 2], tb = [0, 0, 0], on = true;
    const { FA, FB, GA, GB, Fh, Gh } = L;
    const arrows = (f, g) => [...f.map((t, i) => ({ from: [0, i], to: [1, t], cls: f === Fh ? '' : 'a' })), ...g.map((t, i) => ({ from: [1, i], to: [2, t], cls: g === Gh ? '' : 'b' }))];
    mount(root, () => {
      const r = L.ways(ta, tb), more = L.allB.filter(b => L.ways(ta, b).ok).length, less = L.allA.filter(a => L.ways(a, tb).ok).length, clash = i => (on && r.left[i] !== r.right[i] ? ' class="clash"' : '');
      const bad = r.left.findIndex((v, i) => v !== r.right[i]);
      return `<h4>Two entries, compared in the corner</h4>
<p>Click a photo to put it into the next album. τ at the phone is an element of <b>Set</b>(F a, G a), τ at the cloud one of <b>Set</b>(F b, G b).</p>
<div class="bar"><b>τ at the phone</b> ${ta.map((t, i) => button(`${FA[i]} ↦ ${GA[t]}`, null, `data-act="a:${i}" aria-label="phone photo ${FA[i]} is in ${GA[t]}, change it"`)).join('')}</div>
<div class="bar"><b>τ at the cloud</b> ${tb.map((t, i) => button(`${FB[i]} ↦ ${GB[t]}`, null, `data-act="b:${i}" aria-label="cloud photo ${FB[i]} is in ${GB[t]}, change it"`)).join('')}</div>
<div class="bar"><b>upload h</b> ${button('is an arrow', on, 'data-act="on:1"')}${button('is not there', !on, 'data-act="on:0"')}</div>
${on ? `<div class="cols" style="grid-template-columns:repeat(auto-fit,minmax(15rem,1fr))"><div><p>P(id, h): sort, then upload</p>${drawSets([{ name: 'F a', items: FA }, { name: 'G a', items: GA }, { name: 'G b', items: GB }], arrows(ta, Gh), () => false, null)}</div>
<div><p>P(h, id): upload, then sort</p>${drawSets([{ name: 'F a', items: FA }, { name: 'F b', items: FB }, { name: 'G b', items: GB }], arrows(Fh, tb), () => false, null)}</div></div>
<div class="table"><table><tr><th>photo on the phone</th><th scope="col">sort, then upload</th><th scope="col">upload, then sort</th></tr>${FA.map((x, i) => `<tr><th scope="row">${x}</th><td${clash(i)}>${GB[r.left[i]]}</td><td${clash(i)}>${GB[r.right[i]]}</td></tr>`).join('')}</table></div>` : ''}
<ul class="checks" aria-live="polite"><li>${!on ? verdict(true, 'Only identities are left, and they demand nothing. Every pair is natural.') : verdict(r.ok, r.ok ? 'Both ways give the same element of <b>Set</b>(F a, G b). The square commutes, so (τ at the phone, τ at the cloud) is a natural transformation.' : `The two functions differ at photo ${FA[bad]}. This pair is in the product and not in the end.`)}</li>
${on ? `<li>For this τ at the phone, ${more} of the 8 entries at the cloud fit. For this τ at the cloud, ${less} of the 9 entries at the phone ${less === 1 ? 'fits' : 'fit'}.</li>` : ''}
<li><b>Product:</b> 9 · 8 = 72. <b>End:</b> ${on ? L.fitting.length : 72}.</li></ul>`;
    }, e => {
      const [k, v] = (e.act ?? '').split(':');
      if (k === 'a') ta = ta.map((t, i) => (i === +v ? (t + 1) % 3 : t));
      else if (k === 'b') tb = tb.map((t, i) => (i === +v ? 1 - t : t));
      else if (k === 'on') on = v === '1'; else return false;
    });
  });

  register('x7_1-weight', root => {
    let weight = 'phone', on = { phone: true, laptop: true }, pick = 0;
    const size = p => L.F[p].length, set = xs => (xs.length ? `{${xs.join(', ')}}` : '∅');
    const result = {
      phone: () => ['F(phone)', size('phone'), 'The weight is a hom-functor, so the end is the value at that object.'],
      laptop: () => ['F(laptop)', size('laptop'), 'The weight is a hom-functor, so the end is the value at that object.'],
      cloud: () => ['F(cloud)', size('cloud'), 'No upload leaves the cloud, so its hom-functor is empty at the other places, and nothing is compared.'],
      sum: () => ['F(phone) × F(laptop)', size('phone') * size('laptop'), 'Two hom-functors side by side: two free choices, one at each identity.'],
      three: () => ['functions {r, s, t} → F(phone)', size('phone') ** 3, 'Three copies of one hom-functor: a free choice in F(phone) for each of r, s, t.'],
      one: n => ['limit of F', n, on.phone && on.laptop ? 'The weight is constant and no hom-functor. What is left are the photos that all three places agree on.' : on.phone || on.laptop ? 'The weight is constant. One upload is switched off, so one device chooses freely and the other one fixes the entry in the cloud.' : 'The weight is constant and there are no uploads: every choice of three photos counts.'],
    };
    mount(root, () => {
      const r = L.integrate(weight, on), n = r.end.length, [name, k, why] = result[weight](n), t = r.end[pick];
      const show = p => (r.W[p].length ? r.W[p].map(w => `${w} ↦ ${t[p][w]}`).join(', ') : 'nothing to send');
      return `<h4>Put a weight under the integral</h4>
<p>The category is phone → cloud ← laptop, and F gives the photos at each place. Uploading sends 1 ↦ A, 2 ↦ B from the phone and x ↦ A, y ↦ C, z ↦ D from the laptop. We compute ∫<sub>x</sub> <b>Set</b>(W x, F x).</p>
<div class="bar"><b>W x =</b> ${Object.entries(L.WEIGHTS).map(([w, v]) => button(v.name, w === weight, `data-act="w:${w}"`)).join('')}</div>
<div class="bar"><b>Uploads</b> ${button('phone → cloud', on.phone, 'data-act="on:phone"')}${button('laptop → cloud', on.laptop, 'data-act="on:laptop"')}</div>
<div class="table"><table><tr><th scope="col">x</th><th scope="col">W x</th><th scope="col">F x</th><th scope="col">functions W x → F x</th></tr>${L.PLACES.map((p, i) => `<tr><th scope="row">${p}</th><td>${set(r.W[p])}</td><td>${set(L.F[p])}</td><td>${size(p)}<sup>${r.W[p].length}</sup> = ${r.sizes[i]}</td></tr>`).join('')}</table></div>
<ul class="checks" aria-live="polite"><li><b>Product:</b> ${r.sizes.join(' · ')} = ${r.all}. <b>End:</b> ${n}.</li>
<li>${verdict(n === k, `The result is ${name}${weight === 'one' ? '' : `, with ${k} elements`}. ${why}`)}</li>
<li>Element ${pick + 1} of ${n}: at the phone ${show('phone')}; at the laptop ${show('laptop')}; at the cloud ${show('cloud')}.</li></ul>
<div class="bar">${button('Previous', null, `data-act="step:-1"${n < 2 ? ' disabled' : ''}`)}${button('Next', null, `data-act="step:1"${n < 2 ? ' disabled' : ''}`)}</div>`;
    }, e => {
      const [k, v] = (e.act ?? '').split(':');
      if (k === 'w') { weight = v; pick = 0; } else if (k === 'on') { on = { ...on, [v]: !on[v] }; pick = 0; }
      else if (k === 'step') { const n = L.integrate(weight, on).end.length; pick = (pick + +v + n) % n; } else return false;
    });
  });
})();
