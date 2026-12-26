/* String diagrams, drawn from a description of their meaning. Used by build.mjs and by widgets (window.CatsStrings).
   Read right to left (functors) and from the bottom up (natural transformations).

   functor L : C -> D          optional; gives the regions their colours and is checked
   start L                     the strings at the bottom, from left to right
   L [η: -> R L]               one layer. A name passes through; a dot takes strings and gives strings
   [ε: L R -> ] L              the names must fit the strings that arrive, otherwise this throws
   = the straight string       next picture, equal to the previous one; both ends must agree
   start L
   caption Pull the string straight.
   Other lines: "cuts" draws the levels; the string 1 is the identity functor and is drawn dotted. */
(function () {
  const U = 58, H = 66, M = 40;
  const wide = name => 9 * [...name].length; // about the width of a label
  const esc = s => String(s).replace(/[&<>"]/g, c => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;' }[c]));

  function parse(src) {
    const functors = {}, panels = [], out = { functors, panels, caption: '', cuts: false };
    let p = null;
    const open = sign => { p = { sign, start: null, layers: [] }; panels.push(p); };
    for (const line of src.split('\n').map(l => l.trim()).filter(Boolean)) {
      let m;
      if ((m = line.match(/^caption (.+)$/))) out.caption = m[1];
      else if (line === 'cuts') out.cuts = true;
      else if ((m = line.match(/^functor (\S+) : (\S+) -> (\S+)$/))) functors[m[1]] = { from: m[2], to: m[3] };
      else if ((m = line.match(/^=\s*(.*)$/))) open(m[1] || ' ');
      else if ((m = line.match(/^start\b\s*(.*)$/))) {
        if (!p || p.start) { if (p) throw new Error(`String diagram: second "start" without "=": ${line}`); open(null); }
        p.start = m[1].split(/\s+/).filter(Boolean);
      } else {
        if (!p || !p.start) throw new Error(`String diagram: "start" is missing before: ${line}`);
        const cells = [];
        const rest = line.replace(/\[([^\]:]+):([^\]]*?)->([^\]]*)\]|(\S+)/g, (_, name, a, b, wire) => {
          cells.push(wire ? { wire } : { name: name.trim(), in: a.split(/\s+/).filter(Boolean), out: b.split(/\s+/).filter(Boolean) }); return '';
        });
        if (rest.trim() || cells.some(c => c.wire && /[\[\]]/.test(c.wire))) throw new Error(`String diagram: cannot read ${line}`);
        p.layers.push(cells);
      }
    }
    if (!panels.length || panels.some(q => !q.start)) throw new Error('String diagram: every picture needs a "start" line');
    return out;
  }

  // Follow the strings upwards. Each wire runs from one dot (or the bottom) to another (or the top).
  function trace(p, functors, home) {
    const wires = [], dots = [], levels = [];
    const wire = name => { const w = { name, from: null, to: null }; wires.push(w); return w; };
    let now = p.start.map(wire);
    levels.push(now);
    p.layers.forEach((cells, i) => {
      const next = []; let k = 0;
      const take = name => {
        if (!now[k] || now[k].name !== name) throw new Error(`String diagram, layer ${i + 1}: expected the string ${name}, but found ${now[k] ? now[k].name : 'nothing'}`);
        return now[k++];
      };
      for (const c of cells) {
        if (c.wire) { next.push(take(c.wire)); continue; }
        if (!c.in.length && !c.out.length) throw new Error(`String diagram: the dot ${c.name} has no strings`);
        const d = { name: c.name, level: i, in: c.in.map(take), out: c.out.map(wire) };
        d.in.forEach(w => { w.to = d; }); d.out.forEach(w => { w.from = d; });
        dots.push(d); next.push(...d.out);
      }
      if (k < now.length) throw new Error(`String diagram, layer ${i + 1}: the string ${now[k].name} is not mentioned`);
      now = next; levels.push(now);
    });
    // The regions between the strings, from right to left, if all functors are declared.
    let regions = null;
    const typed = levels.flat().every(w => functors[w.name] || w.name === '1');
    if (typed && Object.keys(functors).length) {
      const side = (ws, right) => { let at = right; const r = [at]; for (const w of [...ws].reverse()) if (w.name !== '1') { const f = functors[w.name]; if (f.from !== at) throw new Error(`String diagram: ${w.name} starts in ${f.from}, but the region on its right is ${at}`); r.unshift(at = f.to); } else r.unshift(at); return r; };
      const right = levels.map(ws => [...ws].reverse().find(w => functors[w.name])).filter(Boolean).map(w => functors[w.name].from)[0] ?? home;
      regions = levels.map(ws => side(ws, right));
      if (new Set(regions.map(r => r[0])).size > 1) throw new Error('String diagram: the region on the left changes from level to level');
    }
    return { wires, dots, levels, regions };
  }

  // One x for every wire: neighbours keep their distance, and dots sit in the middle of their strings.
  function place(t) {
    const L = new Map(t.wires.map(w => [w, new Set()])), R = new Map(t.wires.map(w => [w, new Set()]));
    for (const ws of t.levels) for (let i = 1; i < ws.length; i++) { L.get(ws[i]).add(ws[i - 1]); R.get(ws[i - 1]).add(ws[i]); }
    const depth = new Map();
    const far = w => { if (!depth.has(w)) depth.set(w, Math.max(0, ...[...L.get(w)].map(v => far(v) + 1))); return depth.get(w); };
    t.wires.forEach(w => { w.x = far(w); });
    const mid = ws => ws.reduce((s, w) => s + w.x, 0) / ws.length;
    const order = [...t.wires].sort((a, b) => a.x - b.x);
    for (let n = 0; n < 400; n++) for (const w of n % 2 ? order : [...order].reverse()) {
      const pull = [];
      for (const [d, own, other] of [[w.from, 'out', 'in'], [w.to, 'in', 'out']]) if (d && d[other].length) pull.push(mid(d[other]) - mid(d[own]));
      if (!pull.length) continue;
      const lo = Math.max(-Infinity, ...[...L.get(w)].map(v => v.x + 1)), hi = Math.min(Infinity, ...[...R.get(w)].map(v => v.x - 1));
      w.x = Math.max(lo, Math.min(hi, w.x + 0.5 * pull.reduce((a, b) => a + b, 0) / pull.length));
    }
    const least = Math.min(0, ...t.wires.map(w => w.x)); t.wires.forEach(w => { w.x -= least; });
    t.dots.forEach(d => { const s = [d.in, d.out].filter(a => a.length).map(mid); d.x = s.reduce((a, b) => a + b, 0) / s.length; });
    t.width = Math.max(0, ...t.wires.map(w => w.x));
  }

  function panel(p, spec, height, names, home) {
    const t = trace(p, spec.functors, home); place(t);
    // Labels to the right of the last string may need a wider margin.
    const over = [...t.dots.filter(d => d.in.length === 1 || d.out.length === 1).map(d => d.x * U + 14 + wide(d.name)), ...t.wires.filter(w => w.from && w.to).map(w => w.x * U + 12 + wide(w.name))];
    const n = p.layers.length, W = Math.max(t.width * U + 2 * M, ...over.map(v => v + M + 8)), top = height * H, pad = (height - n) * H / 2;
    // Height 0 is the bottom. The dot of layer i sits at (i + 1/2) H.
    const X = x => M + x * U, Y = y => 27 + top - y, dotY = i => pad + (i + 0.5) * H, h = H / 2;
    const at = (w, y) => {
      const bend = (d, dist) => dist < h ? (1 - Math.sqrt(Math.max(0, dist) / h)) ** 2 * (d.x - w.x) : 0;
      return X(w.x + (w.from ? bend(w.from, y - dotY(w.from.level)) : 0) + (w.to ? bend(w.to, dotY(w.to.level) - y) : 0));
    };
    let regions = '', strings = '', labels = '', cuts = '';
    const f = v => v.toFixed(1), edge = i => i <= 0 ? 0 : i > n ? top : dotY(i - 1);
    const steps = (a, b) => { const r = []; for (let k = 0; k <= 24; k++) { const u = k / 24; r.push(a + (b - a) * (u < .5 ? 2 * u * u : 1 - 2 * (1 - u) ** 2)); } return r; };
    if (t.regions) t.levels.forEach((ws, i) => {
      const ys = steps(edge(i), edge(i + 1));
      t.regions[i].forEach((name, k) => {
        const left = y => k ? at(ws[k - 1], y) : 0, right = y => k < ws.length ? at(ws[k], y) : W;
        regions += `<polygon class="r${names.indexOf(name) % 4}" points="${[...ys.map(y => `${f(left(y))},${f(Y(y))}`), ...[...ys].reverse().map(y => `${f(right(y))},${f(Y(y))}`)].join(' ')}"/>`;
      });
    });
    for (const w of t.wires) {
      const a = w.from ? dotY(w.from.level) : 0, b = w.to ? dotY(w.to.level) : top;
      const ys = [...steps(a, (a + b) / 2), ...steps((a + b) / 2, b)];
      strings += `<polyline class="str${w.name === '1' ? ' one' : ''}" points="${ys.map(y => `${f(at(w, y))},${f(Y(y))}`).join(' ')}"/>`;
      if (w.name === '1') continue;
      if (!w.from) labels += `<text x="${f(X(w.x))}" y="${f(Y(0) + 17)}">${esc(w.name)}</text>`;
      if (!w.to) labels += `<text x="${f(X(w.x))}" y="${f(Y(top) - 7)}">${esc(w.name)}</text>`;
      if (w.from && w.to) labels += `<text class="mid" x="${f(X(w.x) + 7 + wide(w.name) / 2)}" y="${f(Y((a + b) / 2) + (spec.cuts ? -6 : 5))}">${esc(w.name)}</text>`;
    }
    if (spec.cuts) for (let i = 1; i < n; i++) cuts += `<line class="cut" x1="4" x2="${f(W - 4)}" y1="${f(Y(pad + i * H))}" y2="${f(Y(pad + i * H))}"/>`;
    for (const d of t.dots) {
      // The name goes beside the dot, on the side where fewer strings are; for a cup or a cap, above it.
      const cup = !d.in.length && d.out.length > 1, cap = !d.out.length && d.in.length > 1, y = Y(dotY(d.level)), fork = d.out.length > 1 && d.in.length === 1;
      labels += `<circle cx="${f(X(d.x))}" cy="${f(y)}" r="5"/><text class="dot" x="${f(X(d.x) + (cup || cap ? 0 : 9 + wide(d.name) / 2))}" y="${f(cup || cap ? y - 10 : fork ? y + 17 : y - 6)}">${esc(d.name)}</text>`;
    }
    if (t.regions) t.regions[0].forEach((name, k) => {
      const ws = t.levels[0], l = k ? X(ws[k - 1].x) : 0, r = k < ws.length ? X(ws[k].x) : W;
      labels += `<text class="reg" x="${f((l + r) / 2)}" y="${f(Y(0) - 7)}">${esc(name)}</text>`;
    });
    const say = cells => cells.map(c => c.wire ?? `${c.name} from ${c.in.join(' ') || 'nothing'} to ${c.out.join(' ') || 'nothing'}`).join(', ');
    return { W, svg: regions + cuts + strings + labels, ends: [p.start.join(' '), t.levels.at(-1).map(w => w.name).join(' ')].map(s => s.split(' ').filter(x => x && x !== '1').join(' ')),
      alt: `start with ${p.start.join(' ') || 'nothing'}${p.layers.map(c => `; then ${say(c)}`).join('')}` };
  }

  function render(src) {
    const spec = typeof src === 'string' ? parse(src) : src;
    const names = [...new Set(Object.values(spec.functors).flatMap(g => [g.from, g.to]))];
    const height = Math.max(1, ...spec.panels.map(p => p.layers.length));
    // A picture without strings is one region: the one on the right of the other pictures.
    const last = spec.panels.flatMap(p => [p.start, ...p.layers.map(l => l.flatMap(c => c.wire ?? c.out))]).map(ws => [...ws].reverse().find(w => spec.functors[w])).find(Boolean);
    const ps = spec.panels.map(p => panel(p, spec, height, names, last && spec.functors[last].from));
    ps.forEach((q, i) => { if (i && q.ends.join('|') !== ps[0].ends.join('|')) throw new Error(`String diagram: the two sides of "=" have different ends: ${ps[0].ends.join(' to ')} and ${q.ends.join(' to ')}`); });
    let x = 0, body = '';
    ps.forEach((q, i) => {
      if (i) { const why = spec.panels[i].sign.trim(), w = Math.max(46, why.length * 7.4 + 16); body += `<text class="eq" x="${(x + w / 2).toFixed(1)}" y="${(27 + height * H / 2 + 7).toFixed(1)}">=</text>${why ? `<text class="why" x="${(x + w / 2).toFixed(1)}" y="${(27 + height * H / 2 + 25).toFixed(1)}">${esc(why)}</text>` : ''}`; x += w; }
      body += `<g transform="translate(${x.toFixed(1)} 0)">${q.svg}</g>`; x += q.W;
    });
    const h = height * H + 54, alt = ps.map(q => q.alt).join('. This equals: ');
    return `<svg class="strings" viewBox="0 0 ${x.toFixed(1)} ${h}" style="max-width:${(x * 1.15).toFixed(0)}px" role="img" aria-label="String diagram, from the bottom up: ${esc(alt)}">${body}</svg>`;
  }

  window.CatsStrings = { parse, render };
})();
