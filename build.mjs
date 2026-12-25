// Turns content/*.md into a static site in dist/. See README.md for the markup.
import { readFileSync, writeFileSync, mkdirSync, cpSync, rmSync, existsSync } from 'node:fs';
import { join } from 'node:path';
import MarkdownIt from 'markdown-it';
import container from 'markdown-it-container';
import katex from 'katex';

const root = import.meta.dirname;
// ONLY=3.1 OUT=/some/dir builds one chapter elsewhere, for working on it in isolation.
const out = process.env.OUT ?? join(root, 'dist');
const read = p => readFileSync(join(root, p), 'utf8');
const esc = s => s.replace(/[&<>"]/g, c => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;' }[c]));
const slug = s => s.toLowerCase().replace(/<[^>]+>|\$[^$]*\$/g, '').replace(/[^a-z0-9]+/g, '-').replace(/^-|-$/g, '');
const lectures = JSON.parse(read('content/lectures.json'));

/* ---------- Lean ---------- */

const LEAN_KW = 'theorem|def|structure|class|inductive|instance|where|by|fun|intro|exact|apply|obtain|refine|cases|have|let|calc|rw|funext|simp|match|with|namespace|open|universe|variable|if|then|else|rfl|first|trivial';
const leanRe = new RegExp(`(/-[\\s\\S]*?-/|--[^\\n]*)|(\\bsorry\\b)|\\b(${LEAN_KW})\\b|\\b(Type|Prop|Nat|Bool)\\b`, 'g');
function highlightLean(src) {
  let html = '', last = 0;
  for (const m of src.matchAll(leanRe)) {
    const cls = m[1] ? 'c' : m[2] ? 'sorry' : m[3] ? 'k' : 't';
    html += esc(src.slice(last, m.index)) + `<span class="${cls}">${esc(m[0])}</span>`;
    last = m.index + m[0].length;
  }
  return html + esc(src.slice(last));
}
// Code on the page is cut out of real files, so whatever `lake build` accepts is what readers see.
function leanRegion(spec) {
  const [file, region] = spec.split('#');
  const m = read(`lean/Cats/${file}`).match(new RegExp(`-- #region ${region}\\n([\\s\\S]*?)\\n-- #endregion`));
  if (!m) throw new Error(`No region "${region}" in lean/Cats/${file}`);
  return `<figure class="lean"><figcaption>lean/Cats/${file}</figcaption><pre tabindex="0"><code>${highlightLean(m[1])}</code></pre></figure>`;
}

/* ---------- Commutative diagrams ---------- */

// Lines: "node A 0 0 [label]" or "A -> B label [bend=N] [dashed] [cat|set|dim]". Units are grid cells.
function diagram(src) {
  const U = 130, V = 100, nodes = {}, arrows = [];
  let caption = '';
  for (const line of src.trim().split('\n').map(l => l.trim()).filter(Boolean)) {
    let m;
    if ((m = line.match(/^caption (.+)$/))) caption = m[1];
    else if ((m = line.match(/^node (\S+) ([\d.-]+) ([\d.-]+)(?: (.+))?$/))) nodes[m[1]] = { x: m[2] * U, y: m[3] * V, label: m[4] ?? m[1] };
    else if ((m = line.match(/^(\S+) -> (\S+) (\S+)(.*)$/))) arrows.push({ a: m[1], b: m[2], label: m[3].replaceAll('~', ' '), bend: Number(m[4].match(/bend=(-?\d+)/)?.[1] ?? 0), cls: ['dashed', 'cat', 'set', 'dim'].filter(c => m[4].includes(c)).join(' ') });
    else throw new Error(`Bad diagram line: ${line}`);
  }
  const text = s => esc(s).replace(/_(\w)/g, '<tspan dy="5" font-size="70%">$1</tspan><tspan dy="-5">\u200b</tspan>');
  // Half the width of a label, in drawing units, and the box that all labels need.
  const half = (s, per) => s.replaceAll('_', '').length * per / 2;
  const box = [];
  let body = '';
  for (const r of arrows) {
    const p = nodes[r.a], q = nodes[r.b];
    if (!p || !q) throw new Error(`Diagram arrow with unknown node: ${r.a} -> ${r.b}`);
    const dx = q.x - p.x, dy = q.y - p.y, len = Math.hypot(dx, dy), nx = dy / len, ny = -dx / len;
    const cx = (p.x + q.x) / 2 + nx * r.bend, cy = (p.y + q.y) / 2 + ny * r.bend;
    const trim = (o, d = 21) => { const l = Math.hypot(cx - o.x, cy - o.y); return [o.x + (cx - o.x) / l * d, o.y + (cy - o.y) / l * d]; };
    // A wide object needs more room beside it than above it.
    const wide = n => Math.max(0, n.label.length - 1) * 5.8 * Math.abs(cx - n.x) / Math.hypot(cx - n.x, cy - n.y);
    const s = trim(p, 21 + wide(p)), e = trim(q, 24 + wide(q)), side = r.bend < 0 ? -1 : 1;
    const hw = half(r.label, 8.5), off = side * (15 + Math.abs(nx) * Math.max(0, hw - 6));
    const lx = (p.x + q.x) / 2 + nx * (r.bend / 2 + off), ly = (p.y + q.y) / 2 + ny * (r.bend / 2 + off);
    box.push([lx - hw, lx + hw]);
    body += `<g class="arr ${r.cls}"><path d="M${s.map(n => n.toFixed(1))} Q${cx.toFixed(1)},${cy.toFixed(1)} ${e.map(n => n.toFixed(1))}" marker-end="url(#ah)"/><text x="${lx.toFixed(1)}" y="${(ly + 5).toFixed(1)}">${text(r.label)}</text></g>`;
  }
  const ns = Object.values(nodes);
  for (const n of ns) body += `<text class="node" x="${n.x}" y="${n.y + 7}">${text(n.label)}</text>`;
  const bend = Math.max(0, ...arrows.map(r => Math.abs(r.bend) / 2 + 14)), pad = 36;
  const xs = ns.flatMap(n => [n.x, n.x - half(n.label, 10) + 28, n.x + half(n.label, 10) - 28]).concat(box.flatMap(([l, r]) => [l + 28, r - 28])), ys = ns.map(n => n.y);
  const x0 = Math.min(...xs) - pad, y0 = Math.min(...ys) - pad - bend * .8, w = Math.max(...xs) + pad - x0, h = Math.max(...ys) + pad + bend * .8 - y0;
  const alt = arrows.map(r => `${r.label}: ${nodes[r.a].label} to ${nodes[r.b].label}`).join('; ');
  return `<figure class="diagram"><svg viewBox="${x0} ${y0} ${w} ${h}" style="max-width:${w * 1.15}px" role="img" aria-label="Diagram. ${esc(alt)}"><defs><marker id="ah" viewBox="0 0 10 10" refX="8" refY="5" markerWidth="8" markerHeight="8" orient="auto-start-reverse"><path d="M1,1 L9,5 L1,9" class="head"/></marker></defs>${body}</svg>${caption ? `<figcaption>${md.renderInline(caption)}</figcaption>` : ''}</figure>`;
}

/* ---------- Markdown ---------- */

const md = new MarkdownIt({ html: true, typographer: false });

function tex(src, display) { return katex.renderToString(src, { displayMode: display, throwOnError: true, strict: 'error' }); }
md.inline.ruler.before('escape', 'math', (state, silent) => {
  if (state.src[state.pos] !== '$') return false;
  const dbl = state.src[state.pos + 1] === '$', d = dbl ? '$$' : '$';
  const end = state.src.indexOf(d, state.pos + d.length);
  if (end < 0) return false;
  if (!silent) state.push('html_inline', '', 0).content = tex(state.src.slice(state.pos + d.length, end), dbl);
  state.pos = end + d.length;
  return true;
});
// @[12:30] links to that moment of the lecture.
md.inline.ruler.before('link', 'timestamp', (state, silent) => {
  const m = state.src.slice(state.pos).match(/^@\[(\d+):(\d\d)\]/);
  if (!m) return false;
  if (!silent) state.push('html_inline', '', 0).content = `<a class="ts" href="https://www.youtube.com/watch?v=${state.env.video}&amp;t=${m[1] * 60 + +m[2]}s" title="Watch this moment of the lecture">${m[1]}:${m[2]}</a>`;
  state.pos += m[0].length;
  return true;
});
// [[s:word]] wears the set-theory hat, [[c:word]] the category-theory hat.
md.inline.ruler.before('link', 'hat', (state, silent) => {
  const m = state.src.slice(state.pos).match(/^\[\[([sc]):(.+?)\]\]/);
  if (!m) return false;
  if (!silent) state.push('html_inline', '', 0).content = `<span class="hat-${m[1]}">${md.renderInline(m[2], state.env)}</span>`;
  state.pos += m[0].length;
  return true;
});

const BOXES = {
  set: 'Set theory', cat: 'Category theory', trap: 'Watch out', cs: 'Computer science view',
  fine: 'Fine print on the lecture', primer: 'Background', say: 'In plain words',
};
for (const [name, label] of Object.entries(BOXES)) {
  md.use(container, name, { render(tokens, i) {
    if (tokens[i].nesting < 0) return name === 'primer' ? '</div></details>\n' : '</section>\n';
    const title = tokens[i].info.trim().slice(name.length).trim();
    if (name === 'primer') return `<details class="box primer"><summary><b>${label}</b> ${md.renderInline(title)}</summary><div>\n`;
    return `<section class="box ${name}"><p class="box-label"><b>${label}</b>${title ? ` ${md.renderInline(title)}` : ''}</p>\n`;
  } });
}
md.use(container, 'pair', { render: (t, i) => t[i].nesting > 0 ? '<div class="pair">\n' : '</div>\n' });

const attrsOf = s => Object.fromEntries([...s.matchAll(/(\w+)=(?:"([^"]*)"|(\S+))/g)].map(m => [m[1], m[2] ?? m[3]]));
const LEVELS = { 1: 'Warm-up', 2: 'Core', 3: 'Deep' };
md.use(container, 'exercise', { render(tokens, i, _o, env) {
  if (tokens[i].nesting < 0) return `<div class="rate" role="group" aria-label="How did it go?"><span>How did it go?</span><button data-rate="again">Not yet</button><button data-rate="shaky">Shaky</button><button data-rate="solid">Solid</button><output></output></div></article>\n`;
  const a = attrsOf(tokens[i].info);
  if (!a.id || !a.title || !LEVELS[a.level] || !a.kind) throw new Error(`Exercise needs id, title, level, kind: ${tokens[i].info}`);
  const n = env.exercises.length + 1, id = `ex-${a.id}`;
  if (env.exercises.some(e => e.id === id)) throw new Error(`Duplicate exercise ${id}`);
  env.exercises.push({ id, n, level: a.level, kind: a.kind, title: md.renderInline(a.title) });
  return `<article class="exercise" id="${id}" data-ex="${env.lecture}/${a.id}"><header><h3>${env.lecture}.${n} ${md.renderInline(a.title)}</h3><p class="tags"><span>${LEVELS[a.level]}</span><span>${esc(a.kind)}</span></p></header>\n`;
} });
md.use(container, 'hint', { render: (t, i) => t[i].nesting > 0 ? `<details class="hint"><summary>Hint${esc(t[i].info.trim().slice(4))}</summary><div>\n` : '</div></details>\n' });
md.use(container, 'solution', { render: (t, i) => t[i].nesting > 0 ? '<div class="solution hidden"><button class="reveal">Show solution</button><div class="solution-body" inert>\n' : '</div></div>\n' });

md.renderer.rules.fence = (tokens, i, _o, env) => {
  const { info, content } = tokens[i], [lang, ...rest] = info.trim().split(/\s+/);
  if (lang === 'lean') {
    const a = attrsOf(info);
    if (a.file) return leanRegion(a.file);
    if (!rest.includes('sketch')) throw new Error('Lean code must come from a file (file=...) or be marked "sketch"');
    return `<figure class="lean"><pre tabindex="0"><code>${highlightLean(content.trimEnd())}</code></pre></figure>`;
  }
  if (lang === 'diagram') return diagram(content);
  if (lang === 'widget') {
    env.widgets.add(rest[0]);
    return `<div class="widget" data-widget="${esc(rest[0])}" data-config="${esc(JSON.stringify(content.trim() ? JSON.parse(content) : {}))}"><p>This part is interactive and needs JavaScript.</p></div>`;
  }
  return `<pre tabindex="0"><code>${esc(content)}</code></pre>`;
};
md.renderer.rules.table_open = () => '<div class="table" tabindex="0"><table>\n';
md.renderer.rules.table_close = () => '</table></div>\n';
md.renderer.rules.heading_open = (tokens, i, _o, env) => {
  const t = tokens[i], text = tokens[i + 1].content, id = slug(text);
  if (t.tag === 'h2') env.toc.push({ id, html: md.renderInline(text) });
  return `<${t.tag} id="${id}">`;
};

/* ---------- Pages ---------- */

function page({ title, main, base = '', nav = '', cls = '', script = '' }) {
  return `<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>${esc(title)}</title>
<link rel="icon" href="data:image/svg+xml,%3Csvg xmlns='http://www.w3.org/2000/svg' viewBox='0 0 32 32'%3E%3Ccircle cx='7' cy='16' r='5' fill='%23b4570a'/%3E%3Ccircle cx='25' cy='16' r='5' fill='%233346b8'/%3E%3Cpath d='M13 16h5' stroke='%23888' stroke-width='3'/%3E%3C/svg%3E">
<script>try{const t=localStorage.getItem('cats:theme');if(t)document.documentElement.dataset.theme=t}catch{}</script>
<link rel="stylesheet" href="${base}katex/katex.min.css">
<link rel="stylesheet" href="${base}style.css">
</head>
<body class="${cls}">
<a class="skip" href="#main">Skip to content</a>
<header class="top"><a href="${base}index.html">Cats</a><nav><a href="${base}glossary.html">Glossary</a><button id="theme">Theme</button></nav></header>
<div class="layout">${nav}<main id="main">
${main}
</main></div>
<script src="${base}exercises.js"></script>
<script src="${base}app.js"></script>
<script src="${base}widgets.js"></script>
${script}</body>
</html>
`;
}

function checkLinks(name, html) {
  const ids = [...html.matchAll(/\sid="([^"]+)"/g)].map(m => m[1]);
  const dup = ids.find((x, i) => x !== 'ah' && ids.indexOf(x) !== i);
  if (dup) throw new Error(`${name}: duplicate id "${dup}"`);
  for (const [, h] of html.matchAll(/href="#([^"]+)"/g)) if (!ids.includes(h)) throw new Error(`${name}: broken link #${h}`);
}

// Links between chapters can only be checked once all of them are built.
const built = {};
const idsOf = html => new Set([...html.matchAll(/\sid="([^"]+)"/g)].map(m => m[1]));

rmSync(out, { recursive: true, force: true });
mkdirSync(join(out, 'katex/fonts'), { recursive: true });
cpSync(join(root, 'node_modules/katex/dist/katex.min.css'), join(out, 'katex/katex.min.css'));
cpSync(join(root, 'node_modules/katex/dist/fonts'), join(out, 'katex/fonts'), { recursive: true, filter: f => !/\.(ttf|woff)$/.test(f) });
for (const f of ['style.css', 'app.js', 'widgets.js', 'widgets']) cpSync(join(root, 'src', f), join(out, f), { recursive: true });

const all = [];
const written = lectures.filter(l => existsSync(join(root, `content/${l.id}.md`)));
const step = (l, rel, word) => (l ? `<a rel="${rel}" href="${l.id}.html"><span>${word}</span>${l.id} ${esc(l.title)}</a>` : '<span></span>');
for (const lec of lectures) {
  const src = `content/${lec.id}.md`;
  if (!existsSync(join(root, src)) || (process.env.ONLY && process.env.ONLY !== lec.id)) continue;
  lec.ready = true;
  lec.url = `${lec.id}.html`;
  const env = { lecture: lec.id, video: lec.video, toc: [], exercises: [], widgets: new Set() };
  const body = md.render(read(src), env);
  all.push(...env.exercises.map(e => ({ key: `${lec.id}/${e.id.slice(3)}`, url: `${lec.url}#${e.id}`, title: `${lec.id}.${e.n} ${e.title}` })));
  const nav = `<nav class="toc" aria-label="In this chapter"><details open><summary>In this chapter</summary><ol>${env.toc.map(t => `<li><a href="#${t.id}">${t.html}</a></li>`).join('')}</ol></details></nav>`;
  const at = written.indexOf(lec);
  const around = `<nav class="around" aria-label="Chapters">${step(written[at - 1], 'prev', 'Previous')}${step(written[at + 1], 'next', 'Next')}</nav>`;
  lec.count = env.exercises.length;
  const head = `<header class="chapter"><p>Lecture ${lec.id}</p><h1>${esc(lec.title)}</h1><p><a href="https://www.youtube.com/watch?v=${lec.video}">Watch the lecture on YouTube</a>. Times such as <span class="ts">12:30</span> jump to that moment in it.</p></header>`;
  const html = page({ title: `${lec.id} ${lec.title}`, main: head + body + around, nav, script: existsSync(join(root, `src/widgets/${lec.id}.js`)) ? `<script src="widgets/${lec.id}.js"></script>\n` : '' });
  checkLinks(src, html);
  built[lec.url] = html;
  writeFileSync(join(out, lec.url), html);
  console.log(`${lec.id}: ${env.exercises.length} exercises, ${env.widgets.size} kinds of widget, ${body.replace(/<[^>]+>/g, ' ').split(/\s+/).length} words`);
}
writeFileSync(join(out, 'exercises.js'), `window.CATS_EXERCISES=${JSON.stringify(all).replaceAll('</', '<\\/')};\n`);

const parts = JSON.parse(read('content/parts.json'));
const list = Object.entries(parts).map(([n, name]) => `<h3>${n}. ${esc(name)}</h3><ul class="lectures">${lectures.filter(l => l.id.split('.')[0] === n).map(l => l.ready
  ? `<li><span>${l.id}</span><div><a href="${l.url}">${esc(l.title)}</a><p>${esc(l.about ?? '')}</p></div><small>${l.count} exercises</small></li>`
  : `<li class="todo"><span>${l.id}</span><div>${esc(l.title)}<p>Not written yet</p></div></li>`).join('')}</ul>`).join('');
writeFileSync(join(out, 'index.html'), page({ title: 'Cats: a companion to Category Theory I', cls: 'home', main: `<h1>Category theory, slowly</h1>
<p>A companion to Bartosz Milewski's <a href="https://www.youtube.com/playlist?list=PLbgaMIhjbmEnaH_LTkxLI7FMa2HsnawM_">Category Theory I</a> lectures, written for computer scientists. Every chapter separates what is said in the language of sets from what is said in the language of categories, and uses Lean for code.</p>
<section id="due"></section>
<h2>How to use it</h2>
<p>Watch a lecture, then read its chapter, or read first if the lecture went too fast. The chapters build on each other, and each one says which earlier idea it needs. When a word is unclear, the <a href="glossary.html">glossary</a> gives its meaning in both languages. Rate each exercise after you try it, and it comes back here when it is time to repeat it.</p>
<h2>Lectures</h2>${list}` }));

const gloss = { video: '', toc: [], exercises: [], widgets: new Set() };
// One table per lecture. content/glossary.md holds the introduction, the table head and the rows of 2.1.
const [glossIntro, glossHead, glossFirst] = read('content/glossary.md').match(/^([\s\S]*?)(\| Word [^\n]*\n\|[-| ]+\n)([\s\S]*)$/).slice(1);
const glossRows = l => (l.id === '2.1' ? glossFirst : existsSync(join(root, `content/glossary/${l.id}.md`)) ? read(`content/glossary/${l.id}.md`) : '').trim();
const glossMd = glossIntro + written.filter(glossRows).map(l => `## ${l.id} ${l.title}\n\n${glossHead}${glossRows(l)}\n`).join('\n');
const glossBody = md.render(glossMd, gloss);
const glossHtml = page({ title: 'Glossary', main: glossBody, nav: `<nav class="toc" aria-label="Lectures"><details open><summary>By lecture</summary><ul>${gloss.toc.map(t => `<li><a href="#${t.id}">${t.html}</a></li>`).join('')}</ul></details></nav>` });
checkLinks('glossary', glossHtml);
writeFileSync(join(out, 'glossary.html'), glossHtml);
built['glossary.html'] = glossHtml;

if (!process.env.ONLY) {
  const bad = [];
  for (const [from, html] of Object.entries(built))
    for (const [, to, id] of html.matchAll(/href="([\w.]+\.html)(?:#([^"]+))?"/g))
      if (to !== 'index.html' && (!built[to] || (id && !idsOf(built[to]).has(id)))) bad.push(`${from}: broken link ${to}${id ? '#' + id : ''}`);
  if (bad.length) throw new Error([...new Set(bad)].join('\n'));
}
