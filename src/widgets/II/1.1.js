// Lecture II 1.1. CatsLogic1_1 is pure and tested in test/II/1.1.test.mjs; the rest draws it.
window.CatsLogic1_1 = (() => {
  // A ray (or a lifeguard) from A = (0, 3) above the surface to B = (7, -4) below it, crossing at x.
  const light = (v1, v2, x) => {
    const d1 = Math.hypot(3, x), d2 = Math.hypot(4, 7 - x);
    // Moving the crossing a little to the right costs time above (left) and saves time below (right).
    return { d1, d2, length: d1 + d2, time: d1 / v1 + d2 / v2, cost: x / d1 / v1, saving: (7 - x) / d2 / v2 };
  };
  const bestCrossing = (v1, v2) => {
    let lo = -10, hi = 20;
    for (let i = 0; i < 80; i++) { const x = (lo + hi) / 2, r = light(v1, v2, x); if (r.cost < r.saving) lo = x; else hi = x; }
    return (lo + hi) / 2;
  };
  // One arrow of length 1 for each crossing from -6 to 14. It turns `turns` times per unit of flight time.
  const arrows = (v1, v2, turns, step = 0.01) => {
    const best = bestCrossing(v1, v2), t0 = light(v1, v2, best).time, points = [[0, 0]];
    let near = [0, 0], first = null, last = null;
    for (let i = 0; i <= Math.round(20 / step); i++) {
      const x = -6 + i * step, a = 2 * Math.PI * turns * (light(v1, v2, x).time - t0), p = points.at(-1), v = [Math.cos(a) * step, Math.sin(a) * step];
      points.push([p[0] + v[0], p[1] + v[1]]);
      if (Math.abs(x - best) <= 2) { near = [near[0] + v[0], near[1] + v[1]]; first ??= points.length - 2; last = points.length - 1; }
    }
    const total = points.at(-1);
    return { best, points, first, last, total: Math.hypot(...total), near: Math.hypot(...near), off: Math.hypot(total[0] - near[0], total[1] - near[1]) };
  };

  // A throw in steps of one second. g = 10, mass 1. h lists the heights, ends included.
  const G = 10;
  const speeds = h => h.slice(1).map((b, i) => b - h[i]);
  const action = h => {
    const kinetic = speeds(h).reduce((s, v) => s + v * v / 2, 0), potential = h.reduce((s, b) => s + G * b, 0);
    return { kinetic, potential, total: kinetic - potential };
  };
  const drops = h => { const v = speeds(h); return v.slice(1).map((w, i) => v[i] - w); };
  const obey = (h, k) => h.map((b, i) => (i === k ? (h[k - 1] + h[k + 1] + G) / 2 : b));

  // A network of weighted sums. weights[l][j][i] goes from neuron i of layer l to neuron j of layer l + 1.
  const network = (input, weights, relu) => {
    const layers = [input], raw = [input];
    weights.forEach((W, l) => {
      const sums = W.map(row => row.reduce((s, w, i) => s + w * layers[l][i], 0));
      raw.push(sums);
      layers.push(relu && l < weights.length - 1 ? sums.map(v => Math.max(0, v)) : sums);
    });
    const on = (l, j) => !relu || l === 0 || l === weights.length || raw[l][j] > 0;
    let paths = input.map((_, i) => [i]);
    for (const W of weights) paths = paths.flatMap(p => W.map((_, j) => [...p, j]));
    return { layers, raw, output: layers.at(-1)[0], paths: paths.map(p => ({ p,
      factors: [...weights.map((W, l) => W[p[l + 1]][p[l]]).reverse(), input[p[0]]],
      value: weights.reduce((v, W, l) => v * W[p[l + 1]][p[l]], input[p[0]]),
      on: p.every((j, l) => on(l, j)) })) };
  };
  return { light, bestCrossing, arrows, speeds, action, drops, obey, network };
})();

(() => {
  const L = window.CatsLogic1_1, { verdict, button, mount, register } = window.CatsUI;
  const minus = s => String(s).replace('-', '−');
  const num = (v, d = 2) => minus(+v.toFixed(d) === 0 ? 0 : +v.toFixed(d));
  const head = id => `<defs><marker id="${id}" viewBox="0 0 10 10" refX="8" refY="5" markerWidth="8" markerHeight="8" markerUnits="userSpaceOnUse" orient="auto"><path d="M1,1 L9,5 L1,9" fill="none" stroke="context-stroke" stroke-width="1.5"/></marker></defs>`;
  const text = (x, y, s, extra = '') => `<text x="${x}" y="${y}" style="font:14px var(--sans);fill:var(--ink)" text-anchor="middle" ${extra}>${s}</text>`;

  register('x1_1-light', root => {
    const kinds = { 'Air above, water below': [4, 3], 'The same speed': [4, 4], 'Slow above, fast below': [3, 4] }, waves = { 'long wave': 1, 'shorter wave': 5, 'very short wave': 20 };
    let kind = 'Air above, water below', x = 3, curve = false, wave = null;
    root.innerHTML = `<h4>Which way is fastest?</h4>
<p>The start A lies 3 above the surface, the end B lies 4 below it and 7 further along. Slide the crossing point.</p>
<div class="bar" data-part="kinds"></div>
<div class="bar"><label for="x11-x">Crossing at</label><input id="x11-x" type="range" min="0" max="7" step="0.1" value="3" style="flex:1;min-width:10rem"><output for="x11-x"></output></div>
<div data-part="view"></div>`;
    const part = n => root.querySelector(`[data-part=${n}]`), slider = root.querySelector('input');
    const draw = () => {
      const [v1, v2] = kinds[kind], r = L.light(v1, v2, x), best = L.bestCrossing(v1, v2), b = L.light(v1, v2, best), straight = L.light(v1, v2, 3), there = Math.abs(x - best) < 0.051;
      part('kinds').innerHTML = Object.keys(kinds).map(k => button(k, k === kind, `data-act="kind:${k}"`)).join('');
      root.querySelector('output').textContent = num(x, 1);
      slider.setAttribute('aria-valuetext', `crossing at ${num(x, 1)}, time ${num(r.time, 3)}`);
      const U = 48, px = v => 40 + v * U, py = v => 170 - v * U;
      const line = (cx, cls, dash = '') => `<path d="M${px(0)},${py(3)} L${px(cx)},${py(0)} L${px(7)},${py(-4)}" fill="none" stroke="var(--${cls})" stroke-width="${dash ? 1.5 : 2.6}" ${dash && 'stroke-dasharray="3 5"'}/>`;
      const picture = `<svg viewBox="0 0 416 385" style="max-width:30rem;margin:auto" role="img" aria-label="Path from A to B, crossing the surface at ${num(x, 1)}">
<rect x="0" y="170" width="416" height="215" fill="var(--cat-bg)"/><path d="M0,170 H416" stroke="var(--soft)"/>
${text(352, 160, `speed ${v1}`)}${text(60, 192, `speed ${v2}`)}
<path d="M${px(x)},95 V245" stroke="var(--line)" stroke-dasharray="4 4"/>
${line(3, 'soft', true)}${line(x, 'set')}
<circle cx="${px(0)}" cy="${py(3)}" r="5" fill="var(--ink)"/><circle cx="${px(7)}" cy="${py(-4)}" r="5" fill="var(--ink)"/><circle cx="${px(x)}" cy="170" r="5" fill="var(--set)"/>
${text(px(0), 16, 'A')}${text(px(7) + 18, py(-4) + 5, 'B')}</svg>`;
      const compare = r.length - straight.length < 0.0005 ? 'This is the straight line, the shortest way.' : `The straight line (dotted) has length ${num(straight.length, 3)} and needs ${num(straight.time, 3)}.`;
      const local = there ? '<b>The two rates agree.</b> A small shift changes nothing, so this is the ray. You found it by looking only at the crossing point.'
        : r.cost < r.saving ? 'A small shift to the right costs less than it saves. So move right.' : 'A small shift to the right costs more than it saves. So move left.';
      let graph = '';
      if (curve) {
        const ys = Array.from({ length: 71 }, (_, i) => L.light(v1, v2, i / 10).time), hi = Math.max(...ys), lo = b.time, gx = v => 30 + v * 50, gy = t => 125 - (t - lo) / (hi - lo) * 100;
        graph = `<svg viewBox="0 0 410 160" style="max-width:30rem;margin:auto" role="img" aria-label="Time for each crossing point. It is least at ${num(best, 2)}."><path d="M30,140 H385" stroke="var(--line)"/><path d="M${ys.map((t, i) => `${gx(i / 10)},${gy(t).toFixed(1)}`).join(' L')}" fill="none" stroke="var(--cat)" stroke-width="2"/><circle cx="${gx(x)}" cy="${gy(r.time)}" r="5" fill="var(--set)"/>${[0, 1, 2, 3, 4, 5, 6, 7].map(i => text(gx(i), 157, i)).join('')}${text(205, 14, 'time needed, for each crossing')}</svg>
<p>The best crossing is at ${num(best, 2)}, with time ${num(b.time, 3)}. At the bottom the curve is flat. That is why a small shift changes nothing there.</p>`;
      }
      let spiral = '';
      if (wave) {
        const a = L.arrows(v1, v2, waves[wave]), xs = a.points.map(p => p[0]), ys = a.points.map(p => p[1]), x0 = Math.min(...xs), y0 = Math.min(...ys), w = Math.max(...xs) - x0, h = Math.max(...ys) - y0, k = 1 / Math.max(w / 360, h / 220);
        const pt = p => `${(20 + (p[0] - x0) * k).toFixed(1)},${(15 + (p[1] - y0) * k).toFixed(1)}`, H = 30 + h * k;
        spiral = `<svg viewBox="0 0 ${Math.max(200, 40 + w * k).toFixed(0)} ${H.toFixed(0)}" style="max-width:26rem;max-height:17rem;margin:auto" role="img" aria-label="Small arrows for all crossings, joined head to tail"><path d="M${a.points.map(pt).join(' L')}" fill="none" stroke="var(--soft)" stroke-width="1"/><path d="M${a.points.slice(a.first, a.last + 1).map(pt).join(' L')}" fill="none" stroke="var(--set)" stroke-width="3"/></svg>
<p aria-live="polite">Every crossing from −6 to 14 contributes a tiny arrow, and the arrow’s direction is set by the time that path takes. Here they are joined head to tail. Orange: the crossings at most 2 away from the best one. If you leave out all the others, the result changes by <b>${num(100 * a.off / a.total, 0)}%</b> of its length. ${wave === 'long wave' ? 'With a long wave the distant paths still matter, so “the” path is a blurred idea.' : wave === 'shorter wave' ? 'Far from the best crossing the arrows turn quickly, and the line curls up and gets nowhere.' : 'The curls contain most of the paths and contribute little, and with a still shorter wave less. What counts is the neighbourhood of the path of least time.'}</p>`;
      }
      part('view').innerHTML = `${picture}
<div class="table"><table><tr><th></th><th>above</th><th>below</th><th>total</th></tr>
<tr><td>length</td><td>${num(r.d1, 3)}</td><td>${num(r.d2, 3)}</td><td>${num(r.length, 3)}</td></tr>
<tr><td>time = length ÷ speed</td><td>${num(r.d1 / v1, 3)}</td><td>${num(r.d2 / v2, 3)}</td><td><b>${num(r.time, 3)}</b></td></tr>
<tr><td>effect of a small shift to the right, per unit</td><td>costs ${num(r.cost, 3)}</td><td>saves ${num(r.saving, 3)}</td><td>${Math.abs(r.cost - r.saving) < 0.0005 ? 'no change' : `${r.cost < r.saving ? 'net saving' : 'net cost'} ${num(Math.abs(r.cost - r.saving), 3)}`}</td></tr></table></div>
<ul class="checks" aria-live="polite"><li><b>Global view:</b> ${there ? 'no crossing on the slider needs less time.' : `this way needs ${num((r.time / b.time - 1) * 100, 2)}% more time than the best one.`} ${compare}</li><li><b>Local view:</b> ${local}</li></ul>
<div class="bar">${button(curve ? 'Hide the curve' : 'Show the time for every crossing', null, 'data-act="curve"')}</div>${graph}
<div class="bar" role="group" aria-label="Quantum view"><span>Add up all paths, for light with a</span>${Object.keys(waves).map(k => button(k, k === wave, `data-act="wave:${k}"`)).join('')}</div>${spiral}`;
    };
    slider.addEventListener('input', () => { x = +slider.value; draw(); });
    root.addEventListener('click', e => {
      const act = e.target.closest('[data-act]')?.dataset.act;
      if (!act) return;
      if (act === 'curve') curve = !curve;
      else if (act.startsWith('kind:')) kind = act.slice(5);
      else wave = wave === act.slice(5) ? null : act.slice(5);
      draw();
      root.querySelector(`[data-act="${CSS.escape(act)}"]`)?.focus({ preventScroll: true });
    });
    draw();
  });

  register('x1_1-throw', root => {
    const presets = { 'Stay on the ground': [0, 0, 0, 0, 0], 'Much too high': [0, 30, 40, 30, 0], 'Lopsided': [0, 30, 10, 0, 0] };
    let which = 'Stay on the ground', h = [...presets[which]], before = null, best = false;
    mount(root, () => {
      const S = L.action(h), d = L.drops(h), v = L.speeds(h), good = d.map(x => Math.abs(x - 10) < 0.06), all = good.every(Boolean), marker = 'x11t';
      const px = i => 40 + i * 80, py = b => 205 - b * 3;
      const poly = (H, style) => `<path d="M${H.map((b, i) => `${px(i)},${py(b).toFixed(1)}`).join(' L')}" fill="none" ${style}/>`;
      const svg = `<svg viewBox="0 -20 400 290" style="max-width:30rem;margin:auto" role="img" aria-label="Heights at the seconds 0 to 4: ${h.map(b => num(b)).join(', ')}">
<path d="M10,205 H390" stroke="var(--line)"/>${best ? poly([0, 15, 20, 15, 0], 'stroke="var(--good)" stroke-dasharray="5 4" stroke-width="2"') : ''}${poly(h, 'stroke="var(--set)" stroke-width="2.4"')}
${h.map((b, i) => `<circle cx="${px(i)}" cy="${py(b)}" r="6" fill="${i % 4 === 0 ? 'var(--ink)' : good[i - 1] ? 'var(--good)' : 'var(--bad)'}"/>${text(px(i), py(b) - 12, num(b))}${text(px(i), 264, `${i} s`)}`).join('')}</svg>`;
      const rows = [1, 2, 3].map(k => `<tr><td>${k}</td><td style="white-space:nowrap">${button('−', null, `style="padding:.35rem .5rem" data-act="down:${k}" aria-label="lower at second ${k}"`)} ${num(h[k])} ${button('+', null, `style="padding:.35rem .5rem" data-act="up:${k}" aria-label="raise at second ${k}"`)}</td><td>${num(v[k - 1])}, ${num(v[k])}</td><td class="${good[k - 1] ? '' : 'clash'}">${num(d[k - 1])}</td><td>${button('Obey here', null, `style="padding:.35rem .5rem" data-act="fix:${k}"`)}</td></tr>`).join('');
      const change = before === null || Math.abs(before - S.total) < 0.005 ? '' : ` (before the last change: ${num(before)}, so it went ${S.total < before ? 'down' : 'up'})`;
      return `<h4>Throw it yourself</h4>
<p>The object leaves the ground at second 0 and is back at second 4. You choose the heights in between, in metres.</p>
<div class="bar">${Object.keys(presets).map(k => button(k, k === which, `data-act="load:${k}"`)).join('')}${button(best ? 'Hide the real throw' : 'Show the real throw', null, 'data-act="best"')}</div>
${svg}
<div class="table"><table><tr><th>s</th><th>height</th><th>speed before, after</th><th>speed lost (law: 10)</th><th></th></tr>${rows}</table></div>
<div class="bar">${button('Obey everywhere, twenty rounds', null, 'data-act="sweep"')}</div>
<ul class="checks" aria-live="polite">
<li><b>Global view:</b> action = kinetic ${num(S.kinetic)} − potential ${num(S.potential)} = <b>${num(S.total)}</b>${change}.</li>
<li><b>Local view:</b> ${verdict(all, all ? 'at each of the three seconds the speed drops by 10, as Newton demands.' : `the law is broken at second ${[1, 2, 3].filter(k => !good[k - 1]).join(' and ')}.`)}</li></ul>
<p>${all ? (h.every((b, i) => Math.abs(b - [0, 15, 20, 15, 0][i]) < 0.005) ? 'This is the real throw. Every other choice of heights has a larger action.' : 'This is the real throw, up to a few centimetres. Every further repair brings it closer.') : 'Press “Obey here” at one of the broken seconds. It looks only at the two neighbouring heights. Watch the action of the whole flight.'}</p>`;
    }, d => {
      const [a, k] = (d.act ?? '').split(':'), old = L.action(h).total;
      if (a === 'best') return void (best = !best);
      if (a === 'load') { which = k; h = [...presets[k]]; before = null; return; }
      if (a === 'up') h[k] = Math.max(h[k], Math.min(h[k] + 5, 60)); else if (a === 'down') h[k] = Math.max(h[k] - 5, -15);
      else if (a === 'fix') h = L.obey(h, +k);
      else if (a === 'sweep') for (let i = 0; i < 60; i++) h = L.obey(h, i % 3 + 1);
      else return false;
      which = null; before = old;
    });
  });

  register('x1_1-network', root => {
    let input = [1, 2], W = [[[1, 1], [2, -1]], [[1, -1], [1, 2]], [[2, -1]]], relu = false, sel = 0;
    const names = [['x₁', 'x₂'], ['y₁', 'y₂'], ['z₁', 'z₂'], ['out']];
    const next = v => (v >= 2 ? -2 : v + 1);
    mount(root, () => {
      const N = L.network(input, W, relu), chosen = N.paths[sel], pos = (l, j) => [38 + l * 112, l === 3 ? 100 : 50 + j * 100];
      let lines = '', labels = '';
      W.forEach((M, l) => M.forEach((row, j) => row.forEach((w, i) => {
        const [x1, y1] = pos(l, i), [x2, y2] = pos(l + 1, j), n = Math.hypot(x2 - x1, y2 - y1), ux = (x2 - x1) / n, uy = (y2 - y1) / n, hot = chosen.p[l] === i && chosen.p[l + 1] === j, t = 0.33;
        const p = `M${(x1 + ux * 20).toFixed(1)},${(y1 + uy * 20).toFixed(1)} L${(x2 - ux * 23).toFixed(1)},${(y2 - uy * 23).toFixed(1)}`;
        lines += `<g class="map${hot ? ' a' : ''}"><path d="${p}" marker-end="url(#x11n)" ${hot ? 'style="stroke-width:3.4"' : ''}/></g>`;
        const lx = x1 + (x2 - x1) * t + 3, ly = y1 + (y2 - y1) * t;
        labels += `<g class="dot" role="button" tabindex="0" aria-label="weight ${w} from ${names[l][i]} to ${names[l + 1][j]}, change it" data-act="w:${l},${j},${i}"><circle cx="${lx}" cy="${ly}" r="11.5" style="stroke-width:1"/><text x="${lx}" y="${ly + 4.5}">${minus(w)}</text></g>`;
      })));
      const dots = N.layers.flatMap((vals, l) => vals.map((v, j) => {
        const [x, y] = pos(l, j), off = relu && (l === 1 || l === 2) && N.raw[l][j] <= 0;
        return `<g class="dot${off ? ' halo' : ''}"><circle cx="${x}" cy="${y}" r="18"/><text x="${x}" y="${y + 4.5}">${minus(v)}</text></g>${text(x, y + (l === 3 ? -26 : j ? 34 : -26), names[l][j])}`;
      })).join('');
      const kept = N.paths.filter(p => p.on), sum = kept.reduce((s, p) => s + p.value, 0), list = kept.filter(p => p.value).map(p => (p.value < 0 ? `(${minus(p.value)})` : p.value)).join(' + ') || '0';
      return `<h4>Layer by layer, or path by path</h4>
<p>Click the number on an arrow to change that weight. Choose a path in the table to see it in the picture.</p>
<div class="bar">${[0, 1].map(i => button(`${names[0][i]} = ${minus(input[i])}`, null, `data-act="in:${i}" aria-label="change input ${i + 1}, now ${input[i]}"`)).join('')}${button('Negative sums become 0', relu, 'data-act="relu"')}</div>
<svg viewBox="0 0 412 200" style="max-width:32rem;margin:auto"><defs>${head('x11n').slice(6, -7)}</defs>${lines}${dots}${labels}</svg>
<div class="table"><table><tr><th>Path</th><th>weights × input</th><th>contributes</th></tr>${N.paths.map((q, i) => `<tr><td>${button(q.p.map((j, l) => names[l][j]).join(' → '), i === sel, `data-act="path:${i}"`)}</td><td>${q.factors.map(f => (f < 0 ? `(${minus(f)})` : f)).join(' · ')}</td><td class="${q.on ? '' : 'clash'}">${q.on ? minus(q.value) : `blocked (${minus(q.value)})`}</td></tr>`).join('')}</table></div>
<ul class="checks" aria-live="polite"><li><b>Local:</b> each neuron adds up what its neighbours on the left send. The last one shows <b>${minus(N.output)}</b>.</li>
<li><b>Global:</b> the ${kept.length} ${relu ? 'paths that are not blocked' : 'paths'} add up to ${kept.length ? `${list} = ` : ''}<b>${minus(sum)}</b>.</li></ul>
<p>${relu ? (kept.length < 8 ? 'A neuron with a dashed ring had a sum of 0 or less and sends 0. Every path through it is blocked. Which paths are blocked depends on the input, so this is no longer one fixed sum.' : 'With this input every sum in the middle is positive. Nothing is blocked, and the switch changes nothing. Try another input.') : 'The two numbers agree for every choice of weights and inputs. The distributive law is the reason, and an exercise proves it for a smaller network.'}</p>`;
    }, d => {
      const [a, v] = (d.act ?? '').split(':');
      if (a === 'in') input[+v] = input[+v] >= 3 ? -3 : input[+v] + 1;
      else if (a === 'relu') relu = !relu;
      else if (a === 'path') sel = +v;
      else if (a === 'w') { const [l, j, i] = v.split(',').map(Number); W[l][j][i] = next(W[l][j][i]); }
      else return false;
    });
  });

  register('x1_1-claims', (root, items) => {
    const names = { fact: 'Established', repair: 'True after a repair', opinion: 'A matter of opinion' };
    let i = 0, answer = null, right = 0, done = false;
    mount(root, () => {
      if (done) return `<h4>Fact or opinion?</h4><p>You agreed with this page on ${right} of ${items.length}.</p><div class="bar">${button('Start again', null, 'data-act="reset"')}</div>`;
      const q = items[i];
      return `<div class="quiz"><h4>Fact or opinion? (${i + 1} of ${items.length})</h4><p>Each sentence sums up something from the lecture. Is it established, is it true once you state it more carefully, or is it a view that reasonable people can reject?</p><blockquote>${q.text}</blockquote>
<div class="bar">${Object.entries(names).map(([k, n]) => (answer ? `<button data-act="say:${k}" aria-pressed="${answer === k}" aria-disabled="true">${n}</button>` : button(n, false, `data-act="say:${k}"`))).join('')}</div>
<div aria-live="polite">${answer ? `<p>${answer === q.answer ? '<span class="ok">✓ Agreed.</span>' : `<span class="no">✗ This page says “${names[q.answer]}”.</span>`} ${q.why}</p><div class="bar">${button(i + 1 < items.length ? 'Next' : 'See result', null, 'data-act="next"')}</div>` : ''}</div></div>`;
    }, d => {
      if (d.act === 'reset') { i = right = 0; answer = null; done = false; }
      else if (d.act === 'next') { answer = null; if (++i === items.length) done = true; }
      else { if (answer) return false; answer = d.act.slice(4); if (answer === items[i].answer) right++; }
    });
  });
})();
