// Lecture 5.1: coproducts. CatsLogic5_1 is pure and tested in test/5.1.test.mjs.
window.CatsLogic5_1 = (() => {
  // A = {x, y} and B = {y, z}. The four things that have to land somewhere, in this order:
  const SOURCES = [['x', 'A'], ['y', 'A'], ['y', 'B'], ['z', 'B']];
  // inj[k] is the point of C that source k is injected to; want[k] the point of C' it must reach.
  // A mediating m : C -> C' needs m[inj[k]] === want[k] for every k.
  const mediators = (inj, want, nC, nD) => {
    const clash = [], free = [], forced = Array(nC).fill(null);
    for (let c = 0; c < nC; c++) {
      const targets = [...new Set(inj.flatMap((t, k) => (t === c ? [want[k]] : [])))];
      if (!targets.length) free.push(c); else if (targets.length > 1) clash.push(c); else forced[c] = targets[0];
    }
    return { clash, free, forced, count: clash.length ? 0 : nD ** free.length };
  };
  function* tuples(n, m) {
    if (n === 0) { yield []; return; }
    for (const rest of tuples(n - 1, m)) for (let v = 0; v < m; v++) yield [...rest, v];
  }
  // For every pair (i', j') into a set of size nD: how many mediating arrows are there?
  const census = (inj, nC, nD) => {
    const r = { demands: 0, none: 0, one: 0, many: 0 };
    for (const want of tuples(inj.length, nD)) {
      const { count } = mediators(inj, want, nC, nD);
      r.demands++; r[count === 0 ? 'none' : count === 1 ? 'one' : 'many']++;
    }
    return r;
  };
  const flaws = (inj, nC) => {
    const hits = Array.from({ length: nC }, (_, c) => inj.filter(t => t === c).length);
    return { merged: hits.flatMap((h, c) => (h > 1 ? [c] : [])), stray: hits.flatMap((h, c) => (h ? [] : [c])) };
  };

  // Four bytes of memory, lowest byte first, and a bool that uses only the first byte.
  const writeInt = n => [0, 8, 16, 24].map(s => (n >> s) & 255);
  const writeBool = (mem, b) => [b ? 1 : 0, ...mem.slice(1)];
  const readInt = mem => mem[0] | (mem[1] << 8) | (mem[2] << 16) | (mem[3] << 24);
  const readBool = mem => (mem[0] === 0 ? false : mem[0] === 1 ? true : null);

  const subsets = ['∅', 'a', 'b', 'c', 'ab', 'ac', 'bc', 'abc'];
  const sub = s => (s === '∅' ? '' : s);
  const ORDERS = [
    { name: 'Numbers with ≤', sign: '≤', items: ['1', '2', '3', '4', '5'], pos: [[0, 0], [0, 1], [0, 2], [0, 3], [0, 4]], leq: (a, b) => +a <= +b, up: 'the larger number (the maximum)', down: 'the smaller number (the minimum)' },
    { name: 'Divisibility', sign: 'divides', items: ['1', '2', '3', '4', '6', '12'], pos: [[0, 0], [-1, 1], [1, 1], [-1, 2], [1, 2], [0, 3]], leq: (a, b) => +b % +a === 0, up: 'the least common multiple', down: 'the greatest common divisor' },
    { name: 'Subsets of {a,b,c}', sign: '⊆', items: subsets, pos: [[0, 0], [-1.4, 1], [0, 1], [1.4, 1], [-1.4, 2], [0, 2], [1.4, 2], [0, 3]], leq: (a, b) => [...sub(a)].every(ch => sub(b).includes(ch)), up: 'the union', down: 'the intersection' },
    { name: 'Prefixes of texts', sign: 'is a prefix of', items: ['""', '"p"', '"q"', '"po"', '"pi"'], pos: [[0, 0], [-.7, 1], [1, 1], [-1.4, 2], [0, 2]], leq: (a, b) => b.slice(1, -1).startsWith(a.slice(1, -1)), up: 'the longer text', down: 'the longest common prefix' },
    { name: 'Two rivals', sign: 'is below', items: ['a', 'b', 'c', 'd'], pos: [[-1, 0], [1, 0], [-1, 1], [1, 1]], leq: (a, b) => a === b || ('ab'.includes(a) && 'cd'.includes(b)), up: 'the higher one', down: 'the lower one' },
  ];
  const bounds = (order, A, B, up = true) => {
    const le = up ? order.leq : (a, b) => order.leq(b, a);
    const candidates = order.items.filter(c => le(A, c) && le(B, c));
    return { candidates, best: candidates.find(c => candidates.every(d => le(c, d))) ?? null };
  };
  const covers = ({ items, leq }) => items.flatMap(a => items.filter(b => a !== b && leq(a, b) && !items.some(c => c !== a && c !== b && leq(a, c) && leq(c, b))).map(b => [a, b]));
  return { SOURCES, mediators, tuples, census, flaws, writeInt, writeBool, readInt, readBool, ORDERS, bounds, covers };
})();

(() => {
  const L = window.CatsLogic5_1, UI = window.CatsUI;
  if (!UI) return;
  const { list, verdict, button, mount } = UI;
  const MARK = '<defs><marker id="mh" viewBox="0 0 10 10" refX="8" refY="5" markerWidth="8" markerHeight="8" markerUnits="userSpaceOnUse" orient="auto"><path d="M1,1 L9,5 L1,9" fill="none" stroke="context-stroke" stroke-width="1.5"/></marker></defs>';
  const and = xs => (xs.length < 2 ? xs.join('') : `${xs.slice(0, -1).join(', ')} and ${xs.at(-1)}`);

  UI.register('x5_1-mediate', root => {
    const candidates = {
      'Tagged copies': [4, [0, 1, 2, 3]], 'Tagged, shuffled': [4, [2, 0, 3, 1]], 'Plain union': [3, [0, 1, 1, 2]],
      'One point too many': [5, [0, 1, 2, 3]], 'Both flaws': [4, [0, 1, 1, 2]],
    };
    const challengers = { 'Keeps all four apart': [4, [0, 1, 2, 3]], 'Merges the two y': [3, [0, 1, 1, 2]], 'Records only the side': [2, [0, 0, 1, 1]], 'One point': [1, [0, 0, 0, 0]] };
    let cand, chal, nC, inj, nD, want, m, sel = null, counted = false;
    const loadC = n => { cand = n; nC = candidates[n][0]; inj = [...candidates[n][1]]; m = Array(nC).fill(null); sel = null; };
    const loadD = n => { chal = n; [nD, want] = challengers[n]; m = Array(nC).fill(null); sel = null; };
    loadC('Tagged copies'); loadD('Keeps all four apart');
    const c = i => String(i + 1), d = i => 'pqrs'[i], src = k => `${L.SOURCES[k][0]} from ${L.SOURCES[k][1]}`, fn = k => (L.SOURCES[k][1] === 'A' ? 'i' : 'j');

    const draw = () => {
      const X = [80, 270, 450], H = 312, gap = 52;
      const pos = (col, i) => col === 0 ? [X[0], i < 2 ? 56 + i * 50 : 206 + (i - 2) * 50] : [X[col], 28 + (H - 28) / 2 + (i - ((col === 1 ? nC : nD) - 1) / 2) * gap];
      const blob = (x, y, h, t) => `<rect class="blob" x="${x - 34}" y="${y}" width="68" height="${h}" rx="34"/><text class="blob-label" x="${x}" y="${y - 6}">${t}</text>`;
      const line = (p, q, cls) => { const l = Math.hypot(q[0] - p[0], q[1] - p[1]), u = [(q[0] - p[0]) / l, (q[1] - p[1]) / l]; return `<g class="map ${cls}"><path d="M${p[0] + u[0] * 19},${p[1] + u[1] * 19} L${q[0] - u[0] * 20},${q[1] - u[1] * 20}" marker-end="url(#mh)"/></g>`; };
      const dot = (col, i, t, where, hint) => { const [x, y] = pos(col, i), on = sel && sel[0] === col && sel[1] === i; return `<g class="dot${on ? ' sel' : ''}" role="button" tabindex="0" aria-pressed="${!!on}" aria-label="${t} in ${where}${hint}" data-dot="${col},${i}"><circle cx="${x}" cy="${y}" r="17"/><text x="${x}" y="${y + 4.5}">${t}</text></g>`; };
      let s = `<svg viewBox="0 0 520 ${H + 8}">${MARK}${blob(X[0], 28, 108, 'A')}${blob(X[0], 178, 108, 'B')}${blob(X[1], 28, H - 28, 'C')}${blob(X[2], 28, H - 28, 'C′')}`;
      s += `<text class="blob-label" x="165" y="20">i</text><text class="blob-label" x="165" y="${H}">j</text><text class="blob-label" x="360" y="20">m</text>`;
      inj.forEach((t, k) => { s += line(pos(0, k), pos(1, t), 'a'); });
      m.forEach((t, k) => { if (t !== null) s += line(pos(1, k), pos(2, t), 'c'); });
      L.SOURCES.forEach(([t, w], k) => { s += dot(0, k, t, w, `, sent to ${c(inj[k])}`); });
      for (let k = 0; k < nC; k++) s += dot(1, k, c(k), 'C', m[k] === null ? ', not sent anywhere yet' : `, sent to ${d(m[k])}`);
      for (let k = 0; k < nD; k++) s += dot(2, k, d(k), 'C′', '');
      return s + '</svg>';
    };

    mount(root, () => {
      const r = L.mediators(inj, want, nC, nD), { merged, stray } = L.flaws(inj, nC);
      const full = !m.includes(null), good = inj.map((t, k) => (m[t] === null ? null : m[t] === want[k])), works = full && good.every(Boolean);
      const users = p => inj.flatMap((t, k) => (t === p ? [k] : []));
      let msg;
      if (r.clash.length) {
        const p = r.clash[0], u = users(p);
        msg = `<b class="no">No m can work here.</b> Point ${c(p)} of C receives ${and(u.map(src))}, but C′ wants them at ${and([...new Set(u.map(k => d(want[k])))])}. A function gives ${c(p)} only one value. This one challenger proves that your C is not a coproduct.`;
      } else if (works) {
        msg = r.count === 1 ? `<b class="ok">m works, and it is the only one that does.</b> ${stray.length ? `Point ${c(stray[0])} is hit by nothing, so its value was up to you, but this C′ has just one point to choose. Try another challenger.` : 'Every point of C is hit by i or j, so every value of m was forced.'}${merged.length ? ` But point ${c(merged[0])} is shared by several elements, and this challenger does not notice, because it wants them at the same place. Try another one.` : ''}`
          : `<b class="no">m works, but so do others: ${r.count} in total.</b> Nothing lands on ${and(r.free.map(c))}, so no triangle says where m should send ${r.free.length > 1 ? 'them' : 'it'}. “Exactly one” fails, so your C is not a coproduct.`;
      } else if (full) msg = '<b>m is a function now, but a triangle does not commute.</b> Look for the ✗ in the table.';
      else msg = `m needs a value for ${and(m.flatMap((v, k) => (v === null ? [c(k)] : [])))}.${merged.length ? ` Point ${c(merged[0])} is shared by several elements. This challenger happens to want them at the same place, so it does not notice.` : ''}`;
      const rows = inj.map((t, k) => `<tr><td>${src(k)}</td><td>${fn(k)}(${L.SOURCES[k][0]}) = ${c(t)}</td><td>${m[t] === null ? '?' : d(m[t])}</td><td>${d(want[k])}</td><td>${good[k] === null ? '' : good[k] ? '<span class="ok">✓</span>' : '<span class="no">✗</span>'}</td></tr>`).join('');
      let table = '';
      if (counted) {
        const conclusion = merged.length && stray.length ? `Both columns of failures are filled: ${and(merged.map(c))} is shared, and ${and(stray.map(c))} is hit by nothing.`
          : merged.length ? `C shares point ${and(merged.map(c))}, so some challengers get no m at all. <b>Existence</b> fails.`
          : stray.length ? `C has ${and(stray.map(c))} left over, so as soon as C′ has two points there are several m. <b>Uniqueness</b> fails.`
          : 'Every challenger of these sizes gets exactly one m. The definition asks for <em>every</em> C′, which takes a proof; it follows in the text.';
        table = `<div class="table"><table><tr><th>Size of C′</th><th>Possible pairs (i′, j′)</th><th>no m</th><th>exactly one m</th><th>several m</th></tr>${[1, 2, 3, 4].map(n => { const q = L.census(inj, nC, n); return `<tr><td>${n}</td><td>${q.demands}</td><td class="${q.none ? 'clash' : ''}">${q.none}</td><td>${q.one}</td><td class="${q.many ? 'clash' : ''}">${q.many}</td></tr>`; }).join('')}</table></div><p>${conclusion}</p>`;
      }
      return `<h4>Is this C a coproduct?</h4>
<p>A = {x, y} and B = {y, z} share the element y. The orange arrows are your candidate (C, i, j). The challenger C′ says where every element should end up. Build m (green, dashed): click a point of C, then a point of C′. To change i or j, click an element of A or B, then a point of C.</p>
<div class="bar"><b>Candidate:</b>${Object.keys(candidates).map(n => button(n, n === cand, `data-act="cand:${n}"`)).join('')}</div>
<div class="bar"><b>Challenger:</b>${Object.keys(challengers).map(n => button(n, n === chal, `data-act="chal:${n}"`)).join('')}</div>
${draw()}
<div class="table"><table><tr><th>Element</th><th>goes to</th><th>and m sends that to</th><th>C′ wants</th><th></th></tr>${rows}</table></div>
<p aria-live="polite">${msg}</p>
<div class="bar">${button('Fill in what is forced', null, 'data-act="fill"')}${button('Clear m', null, 'data-act="clear"')}${button(counted ? 'Hide the count' : 'Try every challenger', null, 'data-act="count"')}</div>${table}`;
    }, a => {
      if (a.act === 'fill') { const { forced } = L.mediators(inj, want, nC, nD); m = m.map((v, k) => forced[k] ?? v); return; }
      if (a.act === 'clear') return void (m = Array(nC).fill(null));
      if (a.act === 'count') return void (counted = !counted);
      if (a.act?.startsWith('cand:')) return loadC(a.act.slice(5));
      if (a.act?.startsWith('chal:')) return loadD(a.act.slice(5));
      const [col, i] = a.dot.split(',').map(Number);
      if (col === 1 && sel?.[0] === 0) { inj[sel[1]] = i; cand = null; sel = null; }
      else if (col === 2) { if (sel?.[0] !== 1) return false; m[sel[1]] = i; sel = null; }
      else sel = sel?.[0] === col && sel[1] === i ? null : [col, i];
    });
  });

  UI.register('x5_1-memory', root => {
    const modes = { enum: 'enum: tag only', union: 'union: payload only', struct: 'struct: both fields', tagged: 'tag + union', sum: 'Lean: Int ⊕ Bool' };
    let mode = 'union', last, mem, field, read;
    const writeI = n => { last = ['int', n]; mem = L.writeInt(n); field.int = n; read = null; };
    const writeB = b => { last = ['bool', b]; mem = L.writeBool(mem, b); field.bool = b; read = null; };
    const reset = () => { mem = [0, 0, 0, 0]; field = { int: 0, bool: false }; writeI(5); };
    reset();
    const raw = kind => (kind === 'int' ? L.readInt(mem) : L.readBool(mem));
    const show = v => `<code>${v === null ? '?' : v}</code>`;
    const result = kind => {
      const right = kind === last[0], v = raw(kind), noun = kind === 'int' ? 'an int' : 'a bool';
      const wrong = kind === 'bool'
        ? (v === null ? `The first byte is ${mem[0]}, which is neither 0 (false) nor 1 (true). What you get is not a boolean at all.` : `You get ${show(v)}, because the first byte happens to be ${mem[0]}. It looks like a sensible answer, and nothing warns you.`)
        : `You get ${show(v)}. The boolean only replaced the first byte, and the other three (${mem.slice(1).join(', ')}) are ${mem.slice(1).some(Boolean) ? 'left over from an earlier int' : 'whatever was there before, here zeros'}.`;
      if (mode === 'enum') return `There is no payload to read. An enum value says <em>which</em> case it is (${last[0].toUpperCase()}) and nothing more. The ${last[0] === 'int' ? 'number' : 'boolean'} was never stored.`;
      if (mode === 'union') return right ? `${show(v)}, which is correct. But only because <em>you</em> remember that ${noun} was written last. The memory does not say so.` : `<span class="no">Wrong case.</span> ${wrong}`;
      if (mode === 'struct') return `${show(field[kind])}. Both fields always exist, so reading never fails. ${right ? 'This one was written last,' : 'But this field was not the one written last,'} ${right ? 'but the struct does not record that.' : 'and the struct cannot tell you. It holds an int <em>and</em> a bool, not one or the other.'}`;
      if (mode === 'tagged') return right ? `The tag says ${last[0].toUpperCase()}, so this read is allowed: ${show(v)}.` : `If the program checks the tag, it sees ${last[0].toUpperCase()} and stops. In C the check is up to the programmer. Without it: ${wrong}`;
      return right ? `The value is ${show(last[0] === 'int' ? `.inl ${last[1]}` : `.inr ${last[1]}`)}, so <code>match</code> runs the <code>${last[0] === 'int' ? '.inl n' : '.inr b'}</code> branch, with <code>${last[0] === 'int' ? 'n' : 'b'} = ${last[1]}</code>.`
        : `There is no way to ask for this. The value is <code>${last[0] === 'int' ? `.inl ${last[1]}` : `.inr ${last[1]}`}</code>, so the branch that has ${noun} is not run. And Lean rejects a <code>match</code> that leaves out the other branch.`;
    };
    const about = {
      enum: 'Only the tag. This is a sum of types with one value each: you know the case, and there is nothing else to know.',
      union: 'Only the payload. The two members share the same bytes, and nothing records which one is valid.',
      struct: 'No sharing: one int and one bool, side by side. This is a product type.',
      tagged: 'A struct (a product!) of a tag and a union. All the information is there. Using it correctly is a matter of discipline.',
      sum: 'The same information as tag + union, but the tag and the payload can only be made together and only be read together.',
    };
    mount(root, () => {
      const cells = mem.map(b => `<td>${b}</td>`).join(''), tag = last[0].toUpperCase();
      const stored = mode === 'enum' ? `<tr><th scope="row">tag</th><td>${tag}</td></tr>`
        : mode === 'struct' ? `<tr><th scope="row">int field</th><td>${field.int}</td></tr><tr><th scope="row">bool field</th><td>${field.bool}</td></tr>`
        : mode === 'sum' ? `<tr><th scope="row">value</th><td><code>${last[0] === 'int' ? `.inl ${last[1]}` : `.inr ${last[1]}`}</code></td></tr>`
        : `${mode === 'tagged' ? `<tr><th scope="row">tag</th><td colspan="4">${tag}</td></tr>` : ''}<tr><th scope="row">4 shared bytes</th>${cells}</tr>`;
      return `<h4>Tag, payload, or both?</h4>
<p>Store an int or a bool, then read it back. Try to read the wrong one.</p>
<div class="bar">${Object.entries(modes).map(([k, n]) => button(n, k === mode, `data-act="mode:${k}"`)).join('')}</div>
<p>${about[mode]}</p>
<div class="bar"><b>Store:</b>${[5, 1, 256].map(n => button(`int ${n}`, last[0] === 'int' && last[1] === n, `data-act="int:${n}"`)).join('')}${[true, false].map(b => button(`bool ${b}`, last[0] === 'bool' && last[1] === b, `data-act="bool:${b}"`)).join('')}</div>
<div class="table"><table>${stored}</table></div>
<div class="bar"><b>Read:</b>${button('as int', read === 'int', 'data-act="read:int"')}${button('as bool', read === 'bool', 'data-act="read:bool"')}</div>
<p aria-live="polite">${read ? result(read) : 'Now read it, as either type.'}</p>
<p><small>A model of a common machine: an int has 4 bytes, lowest byte first; a bool has 1 byte. The languages promise less than this: C leaves some of the bytes unspecified, and in C++ reading the wrong member is undefined behaviour.</small></p>`;
    }, a => {
      const [k, v] = a.act.split(':');
      if (k === 'mode') mode = v; else if (k === 'int') writeI(+v); else if (k === 'bool') writeB(v === 'true'); else read = v;
    });
  });

  UI.register('x5_1-order', root => {
    let k = 1, A = '4', B = '6', active = 'A', up = true;
    const start = [['2', '4'], ['4', '6'], ['a', 'b'], ['"p"', '"q"'], ['a', 'b']];
    mount(root, () => {
      const o = L.ORDERS[k], { candidates, best } = L.bounds(o, A, B, up), max = Math.max(...o.pos.map(p => p[1])), H = max * 62 + 60;
      const at = t => { const p = o.pos[o.items.indexOf(t)]; return [180 + p[0] * 78, H - 30 - p[1] * 62]; };
      const w = t => 15 + Math.max(0, t.length - 1) * 4;
      let s = `<svg viewBox="0 0 360 ${H}" style="max-width:27rem;margin:auto">${MARK}`;
      for (const [a, b] of L.covers(o)) {
        const p = at(a), q = at(b), l = Math.hypot(q[0] - p[0], q[1] - p[1]), u = [(q[0] - p[0]) / l, (q[1] - p[1]) / l];
        s += `<g class="map"><path d="M${p[0] + u[0] * 19},${p[1] + u[1] * 19} L${q[0] - u[0] * 21},${q[1] - u[1] * 21}" marker-end="url(#mh)"/></g>`;
      }
      for (const t of o.items) {
        const [x, y] = at(t), role = [t === A ? 'A' : '', t === B ? 'B' : ''].filter(Boolean).join(' = '), cand = candidates.includes(t);
        const style = t === best ? 'stroke:var(--good);stroke-width:4;fill:var(--cat-bg)' : cand ? 'stroke:var(--cat);stroke-width:2;fill:var(--cat-bg)' : '';
        s += `<g class="dot" role="button" tabindex="0" aria-pressed="${!!role}" aria-label="${t.replaceAll('"', '&quot;')}${role ? `, chosen as ${role}` : ''}${t === best ? ', best candidate' : cand ? ', candidate' : ''}" data-dot="${o.items.indexOf(t)}"><circle cx="${x}" cy="${y}" r="17" style="${style}"/><text x="${x}" y="${y + 4.5}">${t}</text>${role ? `<text x="${x < 180 ? x - w(t) - 8 : x + w(t) + 8}" y="${y - 12}" style="font-weight:700;fill:var(--set);text-anchor:${x < 180 ? 'end' : 'start'}">${role}</text>` : ''}</g>`;
      }
      s += '</svg>';
      const name = up ? 'coproduct' : 'product', rel = (a, b) => (up ? `${a} ${o.sign} ${b}` : `${b} ${o.sign} ${a}`), other = candidates.filter(c => c !== best);
      let msg;
      if (!candidates.length) msg = `<b class="no">No candidates at all.</b> Nothing lies ${up ? 'above' : 'below'} both ${A} and ${B}, so there is not even a first arrow to draw. ${A} and ${B} have no ${name}.`;
      else if (best === null) msg = `<b class="no">Candidates, but no best one.</b> ${and(candidates)} each lie ${up ? 'above' : 'below'} both ${A} and ${B}, and none of them has an arrow ${up ? 'to' : 'from'} all the others. So ${A} and ${B} have no ${name}.`;
      else {
        const why = A === B ? `Here A and B are the same object, and the ${name} is that object again. ${up ? `There is no room for tags: an order has at most one arrow from ${A} to anything, so i and j must be equal.` : `There is no room for pairs: an order has at most one arrow from anything to ${A}, so p and q must be equal.`}`
          : best === A || best === B ? `One of the two already lies ${up ? 'above' : 'below'} the other, so it wins itself.` : '';
        msg = `<b class="ok">The ${name} of ${A} and ${B} is ${best}</b>: ${o[up ? 'up' : 'down']}. ${other.length ? `${other.length > 1 ? `The other candidates are ${and(other)}` : `The only other candidate is ${other[0]}`}, and there is an arrow ${up ? 'from' : 'to'} ${best}${other.length > 1 ? ' for each' : ''}: ${other.map(c => rel(best, c)).join('; ')}.` : 'It is the only candidate.'} ${why}`;
      }
      return `<h4>The best candidate in an order</h4>
<p>Here an arrow means “${o.sign}”. (Arrows that follow by composing are not drawn.) Choose A and B. Blue points are candidates: they have ${up ? 'arrows from both A and B' : 'arrows to both A and B'}.</p>
<div class="bar"><label>Order: <select>${L.ORDERS.map((q, i) => `<option value="${i}"${i === k ? ' selected' : ''}>${q.name}</option>`).join('')}</select></label>${button('Next click sets A', active === 'A', 'data-act="A"')}${button('Next click sets B', active === 'B', 'data-act="B"')}</div>
<div class="bar">${button('Coproduct: look up', up, 'data-act="up"')}${button('Product: look down', !up, 'data-act="down"')}</div>
${s}<p aria-live="polite">${msg}</p>`;
    }, a => {
      if (a.act === 'A' || a.act === 'B') active = a.act;
      else if (a.act) up = a.act === 'up';
      else { const t = L.ORDERS[k].items[+a.dot]; if (active === 'A') { A = t; active = 'B'; } else { B = t; active = 'A'; } }
    });
    root.addEventListener('change', e => {
      k = +e.target.value; [A, B] = start[k]; active = 'A';
      // The page redraws on clicks only, so press the button that is already active.
      root.querySelector(`[data-act="${up ? 'up' : 'down'}"]`).click();
      root.querySelector('select').focus();
    });
  });
})();
