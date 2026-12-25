// Lecture II 2.1. CatsLogic2_1 is pure and tested in test/II/2.1.test.mjs; the rest draws it.
window.CatsLogic2_1 = (() => {
  /* ---------- The running example: people, shops, cities ---------- */
  const PEOPLE = ['Ana', 'Ben', 'Cem'], SHOPS = ['Bakery', 'Florist', 'Grocer'], CITIES = ['Oslo', 'Graz'];
  const lives = [0, 0, 1], isIn = [0, 1, 1];
  const MATCHES = PEOPLE.flatMap((_, p) => SHOPS.flatMap((_, s) => (lives[p] === isIn[s] ? [[p, s]] : [])));
  // A family is { who, shop, city }: three arrays, one entry for each element of the apex.
  const walls = m => m.who.map((_, x) => ({ a: lives[m.who[x]] === m.city[x], b: isIn[m.shop[x]] === m.city[x] }));
  const isCone = m => walls(m).every(w => w.a && w.b);
  const precomp = (m, f) => ({ who: f.map(x => m.who[x]), shop: f.map(x => m.shop[x]), city: f.map(x => m.city[x]) });

  // Objects L with a cone to the diagram: a list of (person, shop) pairs. The first is the limit.
  const APEXES = {
    'All matching pairs': MATCHES,
    'One pair missing': MATCHES.slice(0, 3),
    'One pair twice': [...MATCHES, MATCHES[0]],
    'Four elements, wrong labels': [MATCHES[0], MATCHES[0], MATCHES[2], MATCHES[3]],
  };
  const toCone = (L, u) => ({ who: u.map(l => L[l][0]), shop: u.map(l => L[l][1]), city: u.map(l => isIn[L[l][1]]) });
  // For each element of the apex: the elements of L that have the wanted legs.
  const fitting = (L, m) => m.who.map((p, x) => L.flatMap(([q, s], l) => (q === p && s === m.shop[x] && isIn[s] === m.city[x] ? [l] : [])));
  const arrowsFor = (L, m) => fitting(L, m).reduce((n, c) => n * c.length, 1);
  const census = (L, n) => {
    const fits = MATCHES.map(([p, s]) => L.filter(([q, t]) => q === p && t === s).length);
    return { families: 18 ** n, cones: MATCHES.length ** n, arrows: L.length ** n, reached: fits.filter(k => k).length ** n };
  };

  /* ---------- One thing, many categories ---------- */
  const PLACES = ['J', 'C', 'F', 'K', 'S'];
  const PLACE_NAMES = { J: 'the index category', C: 'the category C', F: 'the functor category [J, C]', K: 'the category of cones over D', S: 'the category Set' };
  // Per place: [role, highlighted ids, sentence]. "in" means: not visible, but it is an element of the marked object.
  const THINGS = {
    'the index i': { J: ['object', ['i'], 'One of the three points of the pattern.'], C: ['points', ['Di'], 'D sends i to the object D(i). The index itself is not here, only its image.'], F: ['none', [], 'Every functor and every transformation has an entry at i, but you cannot see it from outside.'] },
    'the diagram D': { J: ['none', [], 'D starts here. It is a functor on J, not something in J.'], C: ['pieces', ['Di', 'Dj', 'Dk', 'Da', 'Db'], 'A picture made of three objects and two arrows.'], F: ['object', ['D'], 'One point. The whole picture has shrunk to it.'], K: ['none', [], 'D is fixed for the whole category. It is in its name and not among its objects.'] },
    'the object c': { C: ['object', ['c'], 'A possible apex. In our example, the set of orders.'], F: ['none', [], 'c itself is not a functor. Its stand-in is Δc.'], K: ['none', [], 'An object here is a cone. Several of them can have the same apex c.'], S: ['none', [], 'c is no set in general. It only serves as a label: it tells you which hom-set to take.'] },
    'the functor Δc': { C: ['pieces', ['c'], 'A picture in which everything sits on the single point c, and every index arrow becomes the identity.'], F: ['object', ['dc'], 'One point, next to D.'] },
    'one cone μ with apex c': { C: ['pieces', ['ci', 'cj', 'ck'], 'Three arrows out of c, the legs. The walls between them commute.'], F: ['arrow', ['mu'], 'One arrow from Δc to D: a natural transformation.'], K: ['object', ['oc'], 'One point.'], S: ['element', ['Kc'], 'One element of the set Cones(c). From outside you see only the set.'] },
    'one leg μᵢ': { C: ['arrow', ['ci'], 'One arrow, from c to D(i).'], F: ['none', [], 'It is one component of the arrow μ. To see it, you must go down to C.'] },
    'the limit cone π': { C: ['pieces', ['L', 'Li', 'Lj', 'Lk'], 'The object lim D with its three projections.'], F: ['arrow', ['pi'], 'One arrow from Δ(lim D) to D.'], K: ['object', ['oL'], 'The terminal object: exactly one arrow comes in from every cone.'], S: ['none', [], 'It is an element of Cones(lim D), a set which is not drawn here.'] },
    'the arrow m from c to lim D': { C: ['arrow', ['m'], 'An arrow between two apexes, such that every leg of c is m followed by a projection.'], F: ['arrow', ['dm'], 'Δm, the transformation that has m at every index.'], K: ['arrow', ['om'], 'The only arrow from μ to π.'], S: ['element', ['Hc'], 'One element of the hom-set C(c, lim D).'] },
    'an arrow f from c′ to c': { C: ['arrow', ['f'], 'An ordinary arrow. In our example: which order a parcel belongs to.'], F: ['arrow', ['df'], 'Δf, the transformation that has f at every index.'], K: ['arrow', ['of'], 'An arrow from ν to μ, if the legs fit: νⱼ = μⱼ ∘ f. For given f and μ, exactly one ν fits.'], S: ['points', ['Kf', 'Hf'], 'Each of our two functors turns f into a function. Both functions go the other way, from c to c′.'] },
    'the set of all cones with apex c': { C: ['none', [], 'It is not in this picture. Each of its elements is made of arrows of C.'], F: ['homset', ['mu', 'mu2'], 'All arrows from Δc to D together: a hom-set.'], K: ['many', ['oc'], 'All objects with apex c. Only one of them is drawn.'], S: ['object', ['Kc'], 'One point.'] },
    'the hom-set C(c, lim D)': { C: ['homset', ['m'], 'All arrows from c to lim D together. Only one of them is drawn.'], S: ['object', ['Hc'], 'One point.'] },
    'the correspondence at c': { C: ['none', [], 'It translates arrows of C into cones. It is no arrow of C itself.'], S: ['arrow', ['ac'], 'A function between two sets, one-to-one and onto: an isomorphism.'] },
  };
  const ROLES = { object: 'an object', arrow: 'an arrow', element: 'an element of an object', pieces: 'several things', points: 'only its image', homset: 'a hom-set, not one thing', many: 'many objects', none: 'does not appear' };
  const look = (thing, place) => THINGS[thing][place] ?? ['none', [], ''];

  return { PEOPLE, SHOPS, CITIES, MATCHES, APEXES, walls, isCone, precomp, toCone, fitting, arrowsFor, census, PLACES, PLACE_NAMES, THINGS, ROLES, look };
})();

(() => {
  if (!window.CatsUI) return;
  const L = window.CatsLogic2_1, { list, verdict, button, mount, register } = window.CatsUI;
  const ORDERS = ['o₁', 'o₂'], PARCELS = ['p₁', 'p₂', 'p₃'];
  const pairName = ([p, s]) => `(${L.PEOPLE[p]}, ${L.SHOPS[s]})`;
  const num = k => k.toLocaleString('en');
  const marker = '<defs><marker id="mh" viewBox="0 0 10 10" refX="8" refY="5" markerWidth="8" markerHeight="8" markerUnits="userSpaceOnUse" orient="auto"><path d="M1,1 L9,5 L1,9" fill="none" stroke="context-stroke" stroke-width="1.5"/></marker></defs>';

  /* ---------- The map ---------- */
  // Nodes: id: [x, y, label]. Arrows: id: [from, to, label, bend, label position, anchor].
  const DRAW = {
    J: { size: [230, 120], title: 'J, the shape', nodes: { i: [35, 30, 'i'], j: [195, 30, 'j'], k: [115, 92, 'k'] }, arrows: { a: ['i', 'k', 'a'], b: ['j', 'k', 'b', 0, -1] } },
    C: { size: [370, 260], title: 'C, where the limit is wanted', nodes: { cp: [30, 32, 'c′'], c: [130, 32, 'c'], L: [235, 118, 'lim D', 24], Di: [45, 205, 'D(i)'], Dj: [335, 205, 'D(j)'], Dk: [190, 230, 'D(k)'] },
      arrows: { f: ['cp', 'c', 'f'], m: ['c', 'L', 'm', 0, -1], ci: ['c', 'Di', 'μᵢ', 0, -1], cj: ['c', 'Dj', 'μⱼ', 80], ck: ['c', 'Dk', 'μₖ', 0, -1], Li: ['L', 'Di', ''], Lj: ['L', 'Dj', ''], Lk: ['L', 'Dk', ''], Da: ['Di', 'Dk', 'D(a)', 0, -1], Db: ['Dj', 'Dk', 'D(b)'] } },
    F: { size: [300, 160], title: '[J, C], functors', nodes: { dcp: [35, 30, 'Δc′'], dc: [140, 30, 'Δc'], dL: [255, 30, 'Δ lim', 21], D: [140, 130, 'D'] },
      arrows: { df: ['dcp', 'dc', 'Δf'], dm: ['dc', 'dL', 'Δm'], nu: ['dcp', 'D', 'ν', 0, -1], mu: ['dc', 'D', 'μ', 22], mu2: ['dc', 'D', '', -22], pi: ['dL', 'D', 'π'] } },
    K: { size: [300, 80], title: 'Cone(D), cones', nodes: { ocp: [35, 45, 'ν'], oc: [145, 45, 'μ'], oL: [255, 45, 'π'] }, arrows: { of: ['ocp', 'oc', 'f'], om: ['oc', 'oL', 'm'] } },
    S: { size: [330, 160], title: 'Set, sets and functions', nodes: { Hc: [70, 30, 'C(c, lim D)', 44], Kc: [255, 30, 'Cones(c)', 38], Hcp: [70, 130, 'C(c′, lim D)', 46], Kcp: [255, 130, 'Cones(c′)', 40] },
      arrows: { ac: ['Hc', 'Kc', '≅'], acp: ['Hcp', 'Kcp', '≅', 0, -1], Hf: ['Hc', 'Hcp', '– ∘ f', 0, -1], Kf: ['Kc', 'Kcp', '– · f'] } },
  };
  function picture(key, role, hot) {
    const { size: [w, h], nodes, arrows, title } = DRAW[key], half = n => n[3] ?? 17;
    let s = '';
    for (const [id, [from, to, label, bend = 0, side = 1]] of Object.entries(arrows)) {
      const p = nodes[from], q = nodes[to], dx = q[0] - p[0], dy = q[1] - p[1], l = Math.hypot(dx, dy), nx = dy / l, ny = -dx / l;
      const cx = (p[0] + q[0]) / 2 + nx * bend, cy = (p[1] + q[1]) / 2 + ny * bend;
      // Leave each node where its rounded box ends.
      const edge = (n, gap) => { const vx = cx - n[0], vy = cy - n[1], v = Math.hypot(vx, vy), t = Math.min((half(n) + gap) / Math.abs(vx || 1e-9), (15 + gap) / Math.abs(vy || 1e-9)); return [n[0] + vx * Math.min(t, 1), n[1] + vy * Math.min(t, 1), v]; };
      const [x1, y1] = edge(p, 3), [x2, y2] = edge(q, 5), k = bend < 0 ? -1 : side, on = hot.includes(id);
      const wide = Math.abs(nx) * Math.max(0, label.replace('′', '').length * 3.4 - 5); // a long label beside a steep arrow
      const lx = (p[0] + q[0]) / 2 + nx * (bend / 2 + k * (13 + wide)), ly = (p[1] + q[1]) / 2 + ny * (bend / 2 + k * 12) + 5;
      s += `<g class="map${on ? ' hot' : ''}"><path d="M${x1.toFixed(1)},${y1.toFixed(1)} Q${cx.toFixed(1)},${cy.toFixed(1)} ${x2.toFixed(1)},${y2.toFixed(1)}" marker-end="url(#mh)"/><text x="${lx.toFixed(1)}" y="${ly.toFixed(1)}">${label}</text></g>`;
    }
    for (const [id, n] of Object.entries(nodes)) {
      const on = hot.includes(id), dashed = on && role === 'element';
      const style = on ? `fill:var(--cat-bg);stroke:var(--cat);stroke-width:2.5${dashed ? ';stroke-dasharray:4 3' : ''}` : 'fill:var(--panel);stroke:var(--soft)';
      s += `<rect x="${n[0] - half(n)}" y="${n[1] - 15}" width="${2 * half(n)}" height="30" rx="15" style="${style}"/><text x="${n[0]}" y="${n[1] + 5}" text-anchor="middle" style="font:13px var(--sans);fill:var(--ink)">${n[2]}</text>`;
    }
    return `<svg viewBox="0 0 ${w} ${h}" style="max-width:${w * 1.15}px;margin:auto" role="img" aria-label="${title}">${marker}${s}</svg>`;
  }

  register('x2_1-map', root => {
    let thing = 'one cone μ with apex c';
    mount(root, () => {
      const roles = L.PLACES.map(p => [p, ...L.look(thing, p)]), seen = roles.filter(r => ['object', 'arrow', 'element'].includes(r[1]));
      const what = { object: 'an object', arrow: 'an arrow', element: 'an element of an object' };
      const card = ([p, role, hot, text]) => `<div style="border:1px solid var(--line);border-radius:8px;padding:.6rem .7rem;${role === 'none' ? 'opacity:.72' : ''}"><b>${DRAW[p].title}</b>${picture(p, role, hot)}<p>${role === 'none' ? '' : '<b class="hat-c">'}${L.ROLES[role][0].toUpperCase() + L.ROLES[role].slice(1)}.${role === 'none' ? '' : '</b>'} ${text}</p></div>`;
      return `<h4>One thing, five categories</h4>
<p>Pick a thing. Each picture shows what that thing is in that category. A dashed outline means: it is an <em>element</em> of this object, so an arrow-only view cannot show it.</p>
<div class="bar">${Object.keys(L.THINGS).map(t => button(t, t === thing, `data-act="${t}"`)).join('')}</div>
<p aria-live="polite">Now showing <b>${thing}</b>. It is ${list(seen.map(r => `${what[r[1]]} in ${L.PLACE_NAMES[r[0]]}`))}.</p>
<div style="display:grid;gap:.8rem;grid-template-columns:repeat(auto-fit,minmax(min(100%,17rem),1fr))">${roles.map(card).join('')}</div>`;
    }, d => { if (!d.act) return false; thing = d.act; });
  });

  /* ---------- Shared tables ---------- */
  const grid = (title, from, to, values, key) => `<div><b>${title}</b><div class="table"><table class="grid-table"><tr><th></th>${to.map(t => `<th scope="col">${t}</th>`).join('')}</tr>${from.map((f, i) => `<tr><th scope="row">${f}</th>${to.map((t, j) => `<td>${button(values[i] === j ? '●' : '', values[i] === j, `data-cell="${key},${i},${j}" aria-label="${f} goes to ${t}"`)}</td>`).join('')}</tr>`).join('')}</table></div></div>`;
  const familyTable = (names, m, extra) => `<div class="table"><table><tr>${extra ? `<th>${extra.head}</th>` : '<th></th>'}<th>customer</th><th>shop</th><th>city</th><th>walls</th></tr>${L.walls(m).map((w, x) => `<tr><td>${extra ? extra.row(x) : names[x]}</td><td>${L.PEOPLE[m.who[x]]}</td><td>${L.SHOPS[m.shop[x]]}</td><td>${L.CITIES[m.city[x]]}</td><td>${w.a && w.b ? '<span class="ok">✓</span>' : `<span class="no">✗ ${list([...(w.a ? [] : ['customer']), ...(w.b ? [] : ['shop'])])}</span>`}</td></tr>`).join('')}</table></div>`;
  const editors = m => `<div class="cols" style="grid-template-columns:repeat(auto-fit,minmax(min(100%,13rem),1fr))">${grid('customer (μᵢ)', ORDERS, L.PEOPLE, m.who, 'who')}${grid('shop (μⱼ)', ORDERS, L.SHOPS, m.shop, 'shop')}${grid('city (μₖ)', ORDERS, L.CITIES, m.city, 'city')}</div>`;
  const brokenAt = m => L.walls(m).flatMap((w, x) => (w.a && w.b ? [] : [x]));

  /* ---------- Both functors on an arrow ---------- */
  register('x2_1-pull', root => {
    let f, u, m, mode = 'arrows';
    const reset = () => { f = [0, 0, 1]; u = [0, 3]; m = { who: [0, 2], shop: [0, 2], city: [0, 1] }; };
    reset();
    mount(root, () => {
      const unused = [0, 1].filter(o => !f.includes(o)), used = 2 - unused.length;
      const lost = unused.length ? `No parcel belongs to ${ORDERS[unused[0]]}, so what you choose for ${ORDERS[unused[0]]} is lost: ${L.MATCHES.length} different elements of the first set give the same result.` : 'Every order has a parcel. So nothing is lost: different elements of the first set give different results.';
      const reach = `The function goes from a set with ${4 ** 2} elements to one with ${4 ** 3}. It reaches ${4 ** used} of them, namely those where parcels of the same order get the same data.`;
      let body;
      if (mode === 'arrows') {
        const name = l => pairName(L.MATCHES[l]);
        body = `<p>An element of C(Orders, lim D) is a function u. It gives each order a matching pair.</p>${grid('u: order → matching pair', ORDERS, L.MATCHES.map(pairName), u, 'u')}
<b>v = u ∘ f, an element of C(Parcels, lim D)</b><div class="table"><table><tr><th>parcel</th><th>f: its order</th><th>u: the pair of that order</th></tr>${f.map((o, p) => `<tr><td>${PARCELS[p]}</td><td>→ ${ORDERS[o]}</td><td>→ ${name(u[o])}</td></tr>`).join('')}</table></div>
<ul class="checks" aria-live="polite"><li>${verdict(true, 'v is always a function Parcels → lim D. There is nothing to check: composing two arrows that meet is always allowed.')}</li><li>${lost}</li><li>${reach}</li></ul>`;
      } else {
        const n = L.precomp(m, f), bad = brokenAt(m), badN = brokenAt(n);
        const about = !bad.length ? `<li>${verdict(true, 'μ is a cone, so it is an element of Cones(Orders).')}</li><li>${verdict(true, 'ν is a cone too. Each of its rows is a copy of a row of μ, so its walls commute because those of μ do.')}</li><li>${lost}</li><li>${reach}</li>`
          : `<li>${verdict(false, `μ is not a cone: a wall fails at ${list(bad.map(x => ORDERS[x]))}. So it is no element of Cones(Orders), and the functor says nothing about it.`)}</li><li>${badN.length ? `If you copy the rows all the same, the fault is copied along, to ${list(badN.map(x => PARCELS[x]))}.` : `If you copy the rows all the same, ν happens to be a cone, because no parcel belongs to the faulty order.`}</li>`;
        body = `<p>An element of Cones(Orders) is a cone μ: three functions out of Orders, such that customer and shop are in the given city.</p>${editors(m)}
<b>μ, for orders</b>${familyTable(ORDERS, m)}<b>ν, for parcels: every component is composed with f</b>${familyTable(PARCELS, n, { head: 'parcel → order', row: x => `${PARCELS[x]} → ${ORDERS[f[x]]}` })}
<ul class="checks" aria-live="polite">${about}</ul>`;
      }
      return `<h4>One arrow f, two functions</h4>
<p>f says which order each parcel belongs to. Both functors turn f into a function that carries data <em>from orders to parcels</em>, against the direction of f.</p>
<div class="bar">${button('First functor: arrows into lim D', mode === 'arrows', 'data-act="arrows"')}${button('Second functor: cones', mode === 'cones', 'data-act="cones"')}${button('Reset', null, 'data-act="reset"')}</div>
${grid('f: parcel → order', PARCELS, ORDERS, f, 'f')}${body}`;
    }, d => {
      if (d.cell) { const [k, i, j] = d.cell.split(','); (k === 'f' ? f : k === 'u' ? u : m[k])[+i] = +j; return; }
      if (d.act === 'reset') reset(); else if (d.act) mode = d.act; else return false;
    });
  });

  /* ---------- Arrows into L against cones ---------- */
  register('x2_1-match', root => {
    let which, A, u, m;
    const load = n => { which = n; A = L.APEXES[n]; u = [0, Math.min(3, A.length - 1)]; m = L.toCone(A, u); };
    load('All matching pairs');
    const lab = l => `ℓ${'₁₂₃₄₅'[l]}`;
    mount(root, () => {
      const fit = L.fitting(A, m), n = L.arrowsFor(A, m), bad = brokenAt(m), limit = which === 'All matching pairs', c = L.census(A, 2);
      const text = bad.length ? verdict(false, `<b>This is a family and not a cone.</b> At ${list(bad.map(x => ORDERS[x]))} a wall fails. No arrow into L can give it, because the walls of the cone on L commute.`)
        : n === 1 ? verdict(true, `<b>A cone, and exactly one arrow.</b> Read off the arrow: ${fit.map((q, x) => `${ORDERS[x]} ↦ ${lab(q[0])}`).join(', ')}.`)
        : n === 0 ? verdict(false, `<b>A cone, and no arrow.</b> No element of L has the legs that ${list(fit.flatMap((q, x) => (q.length ? [] : [ORDERS[x]])))} needs. So L does not have this cone “inside”.`)
        : verdict(false, `<b>A cone, and ${n} arrows.</b> ${fit.flatMap((q, x) => (q.length > 1 ? [`${ORDERS[x]} can go to ${q.map(lab).join(' or ')}`] : [])).join(', and ')}. The cone does not tell you which arrow it came from.`);
      const verdictL = limit ? verdict(true, 'With this L the two sides match, for this apex and for every other. This is what “limit” says.')
        : which === 'One pair missing' ? verdict(false, `There are ${c.cones} cones and only ${c.arrows} arrows. “At least one arrow” fails for ${c.cones - c.reached} cones.`)
        : which === 'One pair twice' ? verdict(false, `There are ${c.cones} cones and ${c.arrows} arrows. “At most one arrow” fails for every cone that uses (Ana, Bakery).`)
        : verdict(false, `There are ${c.cones} cones and ${c.arrows} arrows, the same number, and still no match: the arrows reach only ${c.reached} of the cones. Equal numbers are not enough. The matching has to be made by the cone on L.`);
      return `<h4>Arrows above, cones below</h4>
<p>L is an object with a cone to the diagram. Change the arrow u and watch the cone u gives. Or change the cone and see which arrows give it.</p>
<div class="bar"><b>L:</b> ${Object.keys(L.APEXES).map(k => button(k, k === which, `data-act="load:${k}"`)).join('')}</div>
<p>${A.map((q, l) => `${lab(l)} = ${pairName(q)}`).join('; ')}.</p>
${n === 1 ? grid('u: order → L', ORDERS, A.map((_, l) => lab(l)), u, 'u') : grid('u: order → L (choose an element to start from an arrow again)', ORDERS, A.map((_, l) => lab(l)), n ? u : [-1, -1], 'u')}
${editors(m)}
<ul class="checks" aria-live="polite"><li>${text}</li><li>${verdictL}</li><li>For two orders there are ${num(c.families)} families of three functions, ${c.cones} of them are cones, and there are ${c.arrows} arrows Orders → L.</li></ul>`;
    }, d => {
      if (d.act) return load(d.act.slice(5));
      if (!d.cell) return false;
      const [k, i, j] = d.cell.split(',');
      if (k === 'u') { u[+i] = +j; m = L.toCone(A, u); return; }
      m[k][+i] = +j;
      const fit = L.fitting(A, m);
      if (fit.every(q => q.length)) u = fit.map((q, x) => (q.includes(u[x]) ? u[x] : q[0]));
    });
  });
  // The pictures of the map, for the test.
  L.DRAW = DRAW;
})();
