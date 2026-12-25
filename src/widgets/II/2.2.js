// Lecture II 2.2. CatsLogic2_2 is pure and tested in test/II/2.2.test.mjs; the rest draws it.
window.CatsLogic2_2 = (() => {
  const { functions, same } = window.CatsLogic;

  /* ---------- One element through the naturality square ---------- */
  // c = people, c' = days. A shirt is a number: 2 * size + colour. A label [size, colour] is what a cone says at one point.
  const PEOPLE = ['Ana', 'Ben', 'Cem'], DAYS = ['Mon', 'Tue'], SIZES = ['S', 'L'], COLOURS = ['red', 'blue'], SHIRTS = [0, 1, 2, 3];
  const label = s => [s >> 1, s & 1];
  // A family of functions: for a set with n elements, how is the label of a shirt reported?
  const FAMILIES = {
    honest: { name: 'Read the label', at: (_n, [a, b]) => [a, b], why: 'It composes with one fixed cone, the true labels, for every set. Looking up a row and reading a label do not disturb each other.' },
    swapped: { name: 'Always report the other colour', at: (_n, [a, b]) => [a, 1 - b], why: 'This is also one fixed cone, with the projections “size” and “the other colour”. The shirts with these two arrows are a limit cone as well. Natural does not mean truthful.' },
    allRed: { name: 'Always report red', at: (_n, [a]) => [a, 0], why: 'It is one fixed cone, so it is natural. But a red and a blue shirt get the same report, and no report ever says blue. This cone is not a limit cone.' },
    two: { name: 'Other colour, but only for sets of two', at: (n, [a, b]) => (n === 2 ? [a, 1 - b] : [a, b]), why: 'Every single component can be undone. But the rule looks at the set, and f leads from a set of two to a set of three. The two days and the three people are treated by different rules.' },
    three: { name: 'Red, but only for sets of three', at: (n, [a, b]) => (n === 3 ? [a, 0] : [a, b]), why: 'As long as nobody on duty has a blue shirt you do not notice. One blue shirt on duty reveals it. A square commutes only if both ways agree for every u.' },
  };
  const component = (fam, u) => u.map(s => FAMILIES[fam].at(u.length, label(s)));
  const chase = (fam, u, f) => {
    const v = f.map(i => u[i]), mu = component(fam, u), viaCone = f.map(i => mu[i]), viaHom = component(fam, v);
    const ok = viaCone.map((p, i) => same(p, viaHom[i]));
    return { v, mu, viaCone, viaHom, ok, commutes: ok.every(Boolean) };
  };
  const census = (fam, n = 3, k = 2) => {
    let all = 0, good = 0;
    for (const u of functions(n, 4)) for (const f of functions(k, n)) { all++; good += chase(fam, u, f).commutes; }
    return { all, good };
  };
  const bijective = (fam, n) => { const seen = new Set([...functions(n, 4)].map(u => JSON.stringify(component(fam, u)))); return seen.size === 4 ** n; };

  /* ---------- Numbers and pairs of numbers ---------- */

  const tri = n => n * (n + 1) / 2, number = (a, b) => tri(a + b) + b;
  const pairOf = n => { let s = 0; while (tri(s + 1) <= n) s++; const b = n - tri(s); return [s - b, b]; };
  const numbering = (n, k) => { const [a, b] = pairOf(n), over = [a + k, b + k], under = pairOf(n + k); return { start: [a, b], over, under, ok: same(over, under) }; };
  const walk = ([p, q], n) => [p + n, q + n];

  /* ---------- Do several projections tell all numbers apart? ---------- */

  const MODS = [2, 3, 4, 6], APEXES = [6, 12, 24];
  const classes = (N, mods) => {
    const map = new Map();
    for (let x = 0; x < N; x++) { const key = mods.map(m => x % m).join(); map.has(key) ? map.get(key).push(x) : map.set(key, [x]); }
    const list = [...map].map(([key, xs]) => ({ profile: key ? key.split(',').map(Number) : [], xs }));
    const combos = mods.reduce((a, b) => a * b, 1);
    const jointlyMono = list.every(c => c.xs.length === 1), all = list.length === combos;
    return { list, combos, jointlyMono, all, limit: jointlyMono && all, monos: mods.filter(m => m >= N) };
  };
  const missing = (N, mods) => { const seen = new Set(classes(N, mods).list.map(c => c.profile.join())); let out = null;
    const go = (i, p) => { if (out) return; if (i === mods.length) { if (!seen.has(p.join())) out = p; return; } for (let r = 0; r < mods[i]; r++) go(i + 1, [...p, r]); }; go(0, []); return out; };

  return { PEOPLE, DAYS, SIZES, COLOURS, SHIRTS, label, FAMILIES, component, chase, census, bijective, tri, number, pairOf, numbering, walk, MODS, APEXES, classes, missing };
})();

(() => {
  if (!window.CatsUI) return;
  const L = window.CatsLogic2_2, { list, verdict, button, mount, register } = window.CatsUI;
  const say = ([a, b]) => `${L.SIZES[a]}, ${L.COLOURS[b]}`;

  register('x2_2-chase', root => {
    let fam = 'honest', u = [0, 3, 2], f = [2, 0];
    const facts = Object.fromEntries(Object.keys(L.FAMILIES).map(k => [k, { ...L.census(k), b2: L.bijective(k, 2), b3: L.bijective(k, 3) }]));
    const grid = (title, from, to, values, key) => `<div><b>${title}</b><div class="table"><table class="grid-table"><tr><th></th>${to.map(t => `<th scope="col">${t}</th>`).join('')}</tr>${from.map((p, i) => `<tr><th scope="row">${p}</th>${to.map((t, j) => `<td>${button(values[i] === j ? '●' : '', values[i] === j, `data-cell="${key},${i},${j}" aria-label="${p} goes to ${t}"`)}</td>`).join('')}</tr>`).join('')}</table></div></div>`;
    const table = (names, values) => `<table>${names.map((n, i) => `<tr><td>${n}</td><td>${values[i]}</td></tr>`).join('')}</table>`;
    mount(root, () => {
      const r = L.chase(fam, u, f), F = L.FAMILIES[fam], n = facts[fam], bad = L.DAYS.filter((_, i) => !r.ok[i]), always = n.good === n.all;
      const names = L.SHIRTS.map(s => say(L.label(s)));
      return `<h4>One element through the square</h4>
<p>f says who is on duty, and u says which shirt a person wears. The family α turns “a shirt for each” into “a size for each and a colour for each”. Choose a rule for α, then change f and u.</p>
<div class="bar"><b>α</b> ${Object.entries(L.FAMILIES).map(([k, g]) => button(g.name, k === fam, `data-act="fam:${k}"`)).join('')}</div>
<div class="cols" style="grid-template-columns:repeat(auto-fit,minmax(15rem,1fr))">${grid('u : person → shirt', L.PEOPLE, names, u, 'u')}${grid('f : day → person', L.DAYS, L.PEOPLE, f, 'f')}</div>
<div style="display:grid;grid-template-columns:1fr 1fr;gap:.2rem .8rem">
<div><b>Start: u</b>${table(L.PEOPLE, u.map(s => names[s]))}</div><div><b>→ with α<sub>c</sub>: the cone μ</b><table><tr><td></td><td>μ₁ size</td><td>μ₂ colour</td></tr>${L.PEOPLE.map((q, i) => `<tr><td>${q}</td><td>${L.SIZES[r.mu[i][0]]}</td><td>${L.COLOURS[r.mu[i][1]]}</td></tr>`).join('')}</table></div>
<div>↓ look up the person with f</div><div>↓ look up the person with f</div>
<div><b>v = u ∘ f</b>${table(L.DAYS, r.v.map(s => names[s]))}</div><div><b>→ with α<sub>c′</sub>, or ↓ from μ</b><table><tr><td></td><td>from v</td><td>from μ</td></tr>${L.DAYS.map((d, i) => `<tr><td>${d}</td><td class="${r.ok[i] ? '' : 'clash'}">${say(r.viaHom[i])}</td><td class="${r.ok[i] ? '' : 'clash'}">${say(r.viaCone[i])}</td></tr>`).join('')}</table></div></div>
<ul class="checks" aria-live="polite">
<li>${verdict(r.commutes, r.commutes ? 'For this u and this f, both ways give the same cone.' : `The two ways disagree on ${list(bad)}. The square does not commute.`)}</li>
<li>${verdict(always, always ? `All ${n.all} choices of f and u agree.` : `Of the ${n.all} choices of f and u, ${n.good ? `only ${n.good} agree` : 'none agrees'}. So the family is not natural.`)}</li>
<li>${verdict(n.b2 && n.b3, n.b2 && n.b3 ? 'Both components are bijections: from the report you can recover the shirts.' : `${!n.b2 && !n.b3 ? 'Neither component is a bijection' : 'The component at the three people is no bijection'}: different shirts get the same report.`)}</li></ul><p>${F.why}</p>`;
    }, d => {
      if (d.cell) { const [k, i, j] = d.cell.split(','); (k === 'u' ? u : f)[+i] = +j; return; }
      if (d.act?.startsWith('fam:')) fam = d.act.slice(4); else return false;
    });
  });

  register('x2_2-pairing', root => {
    const N = 7, U = 46, X = i => 40 + i * U;
    let mode = 'number', cell = [1, 1], start = [0, 0], n = 1, k = 1;
    mount(root, () => {
      const cantor = mode === 'number', m = cantor ? L.number(...cell) : n, r = cantor ? L.numbering(m, k) : { start: L.walk(start, n), over: L.walk(start, n + k), under: L.walk(start, n + k), ok: true };
      const inside = ([a, b]) => a < N && b < N, is = (p, a, b) => p[0] === a && p[1] === b;
      const arrow = (p, q, cls) => { const [x1, y1, x2, y2] = [...p, ...q].map(X), l = Math.hypot(x2 - x1, y2 - y1); if (!l) return ''; const ux = (x2 - x1) / l, uy = (y2 - y1) / l; return `<g class="map ${cls}"><path d="M${x1 + ux * 18},${y1 + uy * 18} L${x2 - ux * 20},${y2 - uy * 20}" marker-end="url(#mh)"/></g>`; };
      let s = '';
      for (let i = 0; i < N; i++) s += `<text class="blob-label" x="${X(i)}" y="14">${i}</text><text class="blob-label" x="9" y="${X(i) + 5}">${i}</text>`;
      for (let a = 0; a < N; a++) for (let b = 0; b < N; b++) {
        const on = a - start[0] === b - start[1] && a >= start[0], t = cantor ? L.number(a, b) : on ? a - start[0] : '';
        const can = cantor ? a + b < 5 : a < 3 && b < 3, sel = is(r.start, a, b), pressed = cantor ? sel : is(start, a, b);
        s += `<g class="dot${sel ? ' sel' : ''}${!cantor && !on ? ' halo' : ''}"${can ? ` role="button" tabindex="0" aria-pressed="${pressed}" aria-label="${cantor ? `number ${t}, the pair (${a}, ${b})` : `start at the pair (${a}, ${b})`}"` : ''} data-cell="${a},${b}"><circle cx="${X(a)}" cy="${X(b)}" r="16"/><text x="${X(a)}" y="${X(b) + 4.5}">${t}</text></g>`;
      }
      const W = X(N - 1) + 24, pr = p => `(${p.join(', ')})`;
      const svg = `<svg viewBox="0 0 ${W} ${W}" style="max-width:24rem;margin:auto"><defs><marker id="mh" viewBox="0 0 10 10" refX="8" refY="5" markerWidth="8" markerHeight="8" markerUnits="userSpaceOnUse" orient="auto"><path d="M1,1 L9,5 L1,9" fill="none" stroke="context-stroke" stroke-width="1.5"/></marker></defs>${s}${arrow(r.start, r.under, cantor ? 'b' : 'c')}${arrow(r.start, r.over, 'c')}</svg>`;
      const gap = [0, 1, 2, 3, 4, 5, 6].flatMap(a => [0, 1, 2, 3, 4, 5, 6].map(b => [a, b])).find(([a, b]) => a - start[0] !== b - start[1] || a < start[0]);
      return `<h4>A bijection, or a natural family?</h4>
<p>Column a, row b: a dot is the pair (a, b), that is, a cone. The number in it is the arrow u that belongs to it. ${cantor ? 'Click a dot to choose u.' : 'Click a dot near the corner to choose the cone that belongs to the arrow 0.'}</p>
<div class="bar">${button('Cantor’s numbering', cantor, 'data-act="mode:number"')}${button('Walk along a diagonal', !cantor, 'data-act="mode:walk"')}</div>
${cantor ? '' : `<div class="bar"><b>u</b> ${[0, 1, 2].map(q => button(q, q === n, `data-act="n:${q}"`)).join('')}</div>`}<div class="bar"><b>f</b> ${[0, 1, 2].map(q => button(q, q === k, `data-act="k:${q}"`)).join('')}</div>
${svg}
<div class="table"><table><tr><th>Compose, then α</th><td>${m}</td><td>→ ${m} + ${k} = ${m + k}</td><td>→ <span class="${r.ok ? 'ok' : 'no'}">${pr(r.under)}</span></td></tr><tr><th>α, then compose</th><td>${m}</td><td>→ ${pr(r.start)}</td><td>→ <span class="${r.ok ? 'ok' : 'no'}">${pr(r.over)}</span></td></tr></table></div>
<ul class="checks" aria-live="polite">
<li>${verdict(r.ok, r.ok ? (k ? 'Both ways end at the same pair.' : 'Both ways agree. That says nothing, because f = 0 is the identity, and the square of an identity always commutes.') : 'The two ways end at different pairs, so this square does not commute.')}</li>
<li>${cantor ? verdict(false, 'Natural: no. With f = 1 or f = 2 it fails for every u. Adding f to both parts of a pair skips many numbers, not f of them.') : verdict(true, `Natural: yes. The arrow u goes to ${pr(start)} + (u, u), so adding f before or after makes no difference.`)}</li>
<li>${cantor ? verdict(true, 'Bijective: yes. Every pair has exactly one number (the picture shows the beginning of an infinite table).') : verdict(false, `Bijective: no. No arrow u reaches the dashed dots, for example ${pr(gap)}. Other starting points only move the diagonal.`)}</li></ul>`;
    }, d => {
      if (d.cell) { const p = d.cell.split(',').map(Number); if (mode === 'number') { if (p[0] + p[1] > 4) return false; cell = p; } else { if (p[0] > 2 || p[1] > 2) return false; start = p; } return; }
      const [a, v] = (d.act ?? '').split(':');
      if (a === 'mode') mode = v; else if (a === 'n') n = +v; else if (a === 'k') k = +v; else return false;
    });
  });

  register('x2_2-classes', root => {
    let N = 12, mods = [3];
    mount(root, () => {
      const r = L.classes(N, mods), clash = r.list.find(c => c.xs.length > 1), lost = L.missing(N, mods), names = mods.map(m => `mod ${m}`);
      const pr = p => `(${p.join(', ')})`;
      const single = !mods.length ? 'No projection chosen. The diagram is empty, and a cone over it is only an apex.'
        : r.monos.length ? `mod ${list(r.monos)} is mono here: on 0, …, ${N - 1} it changes nothing.${mods.length > r.monos.length ? ' The others squish.' : ''}` : `No single projection is mono: ${mods.map(m => `mod ${m} squishes 0 and ${m}`).join('; ')}.`;
      const end = r.limit ? `<b>So this is a limit cone</b>, a product of the ${mods.length} target${mods.length === 1 ? '' : 's'}: every combination of remainders belongs to exactly one number.`
        : !mods.length ? '<b>Not a limit cone.</b> The limit of the empty diagram would be a one-element set.'
        : r.jointlyMono ? '<b>Jointly mono, but not a limit cone.</b> There is nothing superfluous, but something is missing.'
        : r.all ? '<b>Not a limit cone.</b> Nothing is missing, but the apex is too big.' : '<b>Not a limit cone.</b> It fails in both ways.';
      return `<h4>What one projection squishes, another may tell apart</h4>
<p>The apex is a set of numbers. Choose the projections, each a remainder. Numbers in one row look the same to all chosen projections together.</p>
<div class="bar"><b>Apex</b> ${L.APEXES.map(n => button(`0, …, ${n - 1}`, n === N, `data-act="n:${n}"`)).join('')}</div>
<div class="bar"><b>Projections</b> ${L.MODS.map(m => button(`mod ${m}`, mods.includes(m), `data-act="m:${m}"`)).join('')}</div>
<div class="table"><table><tr><th>${names.length ? `(${names.join(', ')})` : 'no information'}</th><th>numbers with these remainders</th></tr>${r.list.map(c => `<tr><td>${pr(c.profile)}</td><td class="${c.xs.length > 1 ? 'clash' : ''}">${c.xs.join(', ')}</td></tr>`).join('')}</table></div>
<ul class="checks" aria-live="polite"><li>${single}</li>
<li>${verdict(r.jointlyMono, r.jointlyMono ? 'Together they are jointly mono: no two numbers share a row.' : `Together they are not jointly mono. Let m₁ and m₂ pick ${clash.xs[0]} and ${clash.xs[1]}: they differ, and every chosen projection gives the same after both.`)}</li>
<li>${verdict(r.all, r.all ? `Every combination occurs (${r.combos === 1 ? 'there is only one' : `all ${r.combos}`}).` : `Only ${r.list.length} of ${r.combos} combinations occur. For example ${pr(lost)} never does, so an arrow for a cone with these values is missing.`)}</li><li>${end}</li></ul>`;
    }, d => {
      const [a, v] = (d.act ?? '').split(':');
      if (a === 'n') N = +v; else if (a === 'm') mods = L.MODS.filter(m => (m === +v) !== mods.includes(m)); else return false;
    });
  });
})();
