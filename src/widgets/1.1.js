// Lecture 1.1. CatsLogic1_1 is pure and tested in test/1.1.test.mjs; the rest draws it.
window.CatsLogic1_1 = (() => {
  /* ----- Two threads, step by step ----- */
  const lock = l => ({ op: 'lock', l, text: `lock ${l}` }), unlock = l => ({ op: 'unlock', l, text: `unlock ${l}` });
  const read = { op: 'read', text: 'read cell into n' }, add = { op: 'add', text: 'n := n + 1' }, write = { op: 'write', text: 'write n to cell' };
  const move = (from, to) => ({ op: 'move', from, to, text: `move 10 from ${from} to ${to}` });
  const twice = p => [p, p];
  const SCENARIOS = [
    { name: 'No lock', programs: twice([read, add, write]), vars: { cell: 0 }, good: v => v.cell === 2,
      goal: 'Both threads add 1 to the same cell. We want 2 at the end.',
      note: 'This is a data race: both threads use the same cell at the same time, at least one of them writes, and nothing makes them take turns.' },
    { name: 'A lock inside every access', programs: twice([lock('L'), read, unlock('L'), add, lock('L'), write, unlock('L')]), vars: { cell: 0 }, good: v => v.cell === 2,
      goal: 'The cell protects itself: every single read and every single write takes the lock. We still want 2.',
      note: 'No data race is left, because no two accesses can overlap. The result can still be wrong, because the other thread can get in between the read and the write. Two safe operations, one after the other, are not one safe operation.' },
    { name: 'One lock around the whole job', programs: twice([lock('L'), read, add, write, unlock('L')]), vars: { cell: 0 }, good: v => v.cell === 2,
      goal: 'Whoever takes the lock keeps it until read, add and write are all done.',
      note: 'This is correct. But the lock could not stay hidden inside the cell: whoever wrote “read, add, write” had to know about it.' },
    { name: 'Two locks, opposite order', programs: [[lock('X'), lock('Y'), move('X', 'Y'), unlock('Y'), unlock('X')], [lock('Y'), lock('X'), move('Y', 'X'), unlock('X'), unlock('Y')]], vars: { X: 50, Y: 50 }, good: v => v.X === 50 && v.Y === 50,
      goal: 'A moves 10 from account X to Y, and B moves 10 from Y to X. Each one first locks the account it takes from. We want 50 and 50 at the end.',
      note: 'Each thread alone is correct. Together they can stop for ever.' },
    { name: 'Two locks, same order', programs: [[lock('X'), lock('Y'), move('X', 'Y'), unlock('Y'), unlock('X')], [lock('X'), lock('Y'), move('Y', 'X'), unlock('Y'), unlock('X')]], vars: { X: 50, Y: 50 }, good: v => v.X === 50 && v.Y === 50,
      goal: 'The same two transfers, but everyone agrees to lock X before Y.',
      note: 'This is correct, thanks to a rule that every program using the accounts must know and follow. It is written in no type and in no interface.' },
  ];
  const start = s => ({ pc: [0, 0], n: [null, null], seen: [0, 0], version: 0, vars: { ...s.vars }, held: {} });
  const next = (s, st, t) => s.programs[t][st.pc[t]] ?? null;
  const status = (s, st, t) => {
    const i = next(s, st, t);
    return !i ? 'done' : i.op === 'lock' && st.held[i.l] !== undefined ? 'blocked' : 'ready';
  };
  const step = (s, st, t) => {
    if (status(s, st, t) !== 'ready') return null;
    const i = next(s, st, t), r = structuredClone(st);
    r.pc[t]++;
    if (i.op === 'lock') r.held[i.l] = t;
    if (i.op === 'unlock') delete r.held[i.l];
    if (i.op === 'read') { r.n[t] = r.vars.cell; r.seen[t] = r.version; }
    if (i.op === 'add') r.n[t]++;
    if (i.op === 'write') { r.vars.cell = r.n[t]; r.version++; }
    if (i.op === 'move') { r.vars[i.from] -= 10; r.vars[i.to] += 10; }
    return r;
  };
  const verdictOf = (s, st) => {
    const q = [0, 1].map(t => status(s, st, t));
    if (q.includes('ready')) return 'running';
    return q.includes('blocked') ? 'deadlock' : s.good(st.vars) ? 'good' : 'wrong';
  };
  // A thread that has read but not yet written, while somebody else wrote in between.
  const stale = (s, st, t) => st.n[t] !== null && st.seen[t] !== st.version && s.programs[t].slice(st.pc[t]).some(i => i.op === 'write');
  const countSchedules = s => {
    const memo = new Map();
    const go = st => {
      const key = JSON.stringify([st.pc, st.n, st.vars, st.held]);
      if (memo.has(key)) return memo.get(key);
      const v = verdictOf(s, st), out = { good: 0, wrong: 0, deadlock: 0 };
      if (v !== 'running') out[v] = 1;
      else for (const t of [0, 1]) { const r = step(s, st, t); if (r) for (const [k, c] of Object.entries(go(r))) out[k] += c; }
      memo.set(key, out);
      return out;
    };
    return go(start(s));
  };

  /* ----- Building blocks ----- */
  const BLOCKS = {
    evens: { from: 'List Nat', to: 'List Nat', run: xs => xs.filter(n => n % 2 === 0), says: 'keep the even numbers' },
    squares: { from: 'List Nat', to: 'List Nat', run: xs => xs.map(n => n * n), says: 'square every number' },
    reverse: { from: 'List Nat', to: 'List Nat', run: xs => [...xs].reverse(), says: 'turn the list around' },
    sum: { from: 'List Nat', to: 'Nat', run: xs => xs.reduce((a, b) => a + b, 0), says: 'add everything up' },
    count: { from: 'List Nat', to: 'Nat', run: xs => xs.length, says: 'count the entries' },
    double: { from: 'Nat', to: 'Nat', run: n => 2 * n, says: 'times two' },
    isEven: { from: 'Nat', to: 'Bool', run: n => n % 2 === 0, says: 'is the number even?' },
  };
  const LISTS = [[]];
  for (let i = 0; i < LISTS.length; i++) if (LISTS[i].length < 3) for (let n = 0; n < 5; n++) LISTS.push([...LISTS[i], n]);
  // Position of the first block that does not fit the one before it, or -1.
  const misfit = names => names.findIndex((b, i) => BLOCKS[b].from !== (i ? BLOCKS[names[i - 1]].to : 'List Nat'));
  const runPipe = (names, xs) => names.reduce((v, b) => BLOCKS[b].run(v), xs);
  const agree = (p, q) => LISTS.every(xs => JSON.stringify(p(xs)) === JSON.stringify(q(xs)));
  const samePipe = (p, q) => misfit(p) < 0 && misfit(q) < 0 && agree(xs => runPipe(p, xs), xs => runPipe(q, xs));
  // Blocks that can be taken out without any difference on the test lists.
  const idle = names => names.map((_, i) => i).filter(i => samePipe(names, names.filter((_, j) => j !== i)));
  const GOALS = [
    { text: 'the sum of the squares of the even numbers', pipe: ['evens', 'squares', 'sum'] },
    { text: 'how many even numbers there are', pipe: ['evens', 'count'] },
    { text: 'whether the sum is even', pipe: ['sum', 'isEven'] },
  ];

  /* ----- Forgetting details ----- */
  const PROGRAMS = [
    { text: 'n + n', time: 'constant', type: 'Nat → Nat', f: n => n + n },
    { text: '2 * n', time: 'constant', type: 'Nat → Nat', f: n => 2 * n },
    { text: 'start at 0, add 2, n times', time: 'grows with n', type: 'Nat → Nat', f: n => { let r = 0; for (let i = 0; i < n; i++) r += 2; return r; } },
    { text: 'n * n', time: 'constant', type: 'Nat → Nat', f: n => n * n },
    { text: 'start at 0, add n, n times', time: 'grows with n', type: 'Nat → Nat', f: n => { let r = 0; for (let i = 0; i < n; i++) r += n; return r; } },
    { text: 'n % 2 == 0', time: 'constant', type: 'Nat → Bool', f: n => n % 2 === 0 },
    { text: '(n * n) % 2 == 0', time: 'constant', type: 'Nat → Bool', f: n => (n * n) % 2 === 0 },
    { text: 'subtract 2 while n ≥ 2, then test n == 0', time: 'grows with n', type: 'Nat → Bool', f: n => { while (n >= 2) n -= 2; return n === 0; } },
  ].map(p => ({ ...p, answers: Array.from({ length: 30 }, (_, n) => p.f(n)).join() }));
  const DETAILS = { text: 'Program text', time: 'Running time', answers: 'Answers', type: 'Type' };
  const QUESTIONS = { text: 'Which one is easiest to read?', time: 'Which ones become slow for large n?', answers: 'Which can replace which without changing any result?', type: 'Whose result can I pass to something that wants a number?' };
  const groups = keep => {
    const m = new Map();
    PROGRAMS.forEach((p, i) => { const k = keep.map(d => p[d]).join('|'); m.set(k, [...(m.get(k) ?? []), i]); });
    return [...m.values()];
  };
  const answerable = (keep, detail) => groups(keep).every(g => g.every(i => PROGRAMS[i][detail] === PROGRAMS[g[0]][detail]));

  return { SCENARIOS, start, next, status, step, verdictOf, stale, countSchedules, BLOCKS, LISTS, misfit, runPipe, samePipe, idle, GOALS, PROGRAMS, DETAILS, QUESTIONS, groups, answerable };
})();

(() => {
  if (!window.CatsUI) return;
  const L = window.CatsLogic1_1, { button, mount, verdict, register } = window.CatsUI;
  const off = (label, data) => `<button ${data} aria-disabled="true" style="opacity:.45;cursor:not-allowed">${label}</button>`;
  const T = ['A', 'B'];

  register('x1_1-race', root => {
    let k = 0, past, st, log, table;
    const load = i => { k = i; st = L.start(L.SCENARIOS[k]); past = []; log = []; table = false; };
    load(0);
    mount(root, () => {
      const s = L.SCENARIOS[k], v = L.verdictOf(s, st), locks = [...new Set(s.programs.flat().filter(i => i.l).map(i => i.l))].sort();
      const usesCell = 'cell' in s.vars, stale = [0, 1].filter(t => L.stale(s, st, t)), blocked = [0, 1].filter(t => L.status(s, st, t) === 'blocked');
      const listing = t => `<div class="table"><table><tr><th scope="col">Thread ${T[t]}</th></tr>${s.programs[t].map((i, j) => `<tr><td class="${j === st.pc[t] ? 'hot' : ''}">${j < st.pc[t] ? '<span class="ok" aria-label="done">✓</span> ' : j === st.pc[t] ? '▶ ' : ''}<code>${i.text}</code></td></tr>`).join('')}</table></div>`;
      const facts = [
        ...Object.entries(st.vars).map(([n, x]) => [n === 'cell' ? 'shared cell' : `account ${n}`, x]),
        ...(usesCell ? [0, 1].map(t => [`n of ${T[t]} (private)`, st.n[t] ?? 'not set']) : []),
        ...locks.map(l => [`lock ${l}`, st.held[l] === undefined ? 'free' : `held by ${T[st.held[l]]}`]),
      ];
      let say;
      if (v === 'deadlock') say = '<b class="no">Deadlock.</b> A holds X and waits for Y. B holds Y and waits for X. Neither can move, and neither will ever give up its lock. No error is reported: the program just stands still.';
      else if (v === 'wrong') say = `<b class="no">Finished with ${st.vars.cell} instead of 2.</b> Both threads read the same old value, and the second write covered up the first. One addition is lost.`;
      else if (v === 'good') say = `<b class="ok">Finished with the right result.</b> ${table ? 'The count below shows the other schedules.' : 'That is this one schedule. Can you find another that goes wrong? Restart, or count them all.'}`;
      else if (stale.length) say = `${stale.map(t => T[t]).join(' and ')} worked from a value that is now out of date: the cell was changed after ${T[stale[0]]} read it. When ${T[stale[0]]} writes, the other thread’s addition will be lost.`;
      else if (blocked.length) { const t = blocked[0], l = L.next(s, st, t).l; say = `${T[t]} wants lock ${l}, but ${T[st.held[l]]} holds it. ${T[t]} has to wait until ${T[st.held[l]]} unlocks it.`; }
      else if (!log.length) say = 'You are the scheduler: the part of the operating system that decides which thread runs next. Press a button to run one line.';
      else if (usesCell && st.n[0] !== null && st.n[1] !== null && st.version === 0) say = 'Both threads have read the cell, and neither has written yet. Both work from 0, so whatever you do now, one addition will be lost.';
      else if (locks.length === 2 && Object.keys(st.held).length === 1 && log.length === 1) say = `${T[Object.values(st.held)[0]]} has its first lock. What happens if the other thread goes next?`;
      else say = 'So far nothing has gone wrong. Which thread should run next?';
      const run = t => { const q = L.status(s, st, t), text = q === 'done' ? `${T[t]} is finished` : q === 'blocked' ? `${T[t]} is waiting` : `Run one line of ${T[t]}`; return q === 'ready' ? button(text, null, `data-act="run:${t}"`) : off(text, `data-act="run:${t}"`); };
      let counts = '';
      if (table) {
        const c = L.countSchedules(s), total = c.good + c.wrong + c.deadlock;
        counts = `<div class="table"><table><tr><th>All schedules</th><th>Right result</th><th>Wrong result</th><th>Deadlock</th></tr><tr><td>${total}</td><td>${c.good}</td><td class="${c.wrong ? 'clash' : ''}">${c.wrong}</td><td class="${c.deadlock ? 'clash' : ''}">${c.deadlock}</td></tr></table></div><p>${s.note} (These are numbers of schedules, not probabilities. On a real machine some schedules are far more common than others, which is why such mistakes can stay hidden in testing.)</p>`;
      }
      return `<h4>You are the scheduler</h4>
<div class="bar">${L.SCENARIOS.map((q, i) => button(q.name, i === k, `data-act="load:${i}"`)).join('')}</div>
<p>${s.goal}</p>
<div class="bar">${run(0)}${run(1)}${log.length ? button('Undo', null, 'data-act="undo"') + button('Restart', null, 'data-act="restart"') : off('Undo', 'data-act="undo"') + off('Restart', 'data-act="restart"')}</div>
<p aria-live="polite">${say}</p>
<div style="display:grid;grid-template-columns:1fr 1fr;gap:.8rem">${listing(0)}${listing(1)}</div>
<div class="table"><table><tr>${facts.map(f => `<th>${f[0]}</th>`).join('')}</tr><tr>${facts.map(f => `<td>${f[1]}</td>`).join('')}</tr></table></div>
<p>Schedule so far: ${log.length ? log.map(t => T[t]).join(' ') : 'nothing has run'}</p>
<div class="bar">${button(table ? 'Hide the count' : 'Count all schedules', null, 'data-act="count"')}</div>${counts}`;
    }, d => {
      const [what, arg] = d.act.split(':');
      if (what === 'load') load(+arg);
      else if (what === 'count') table = !table;
      else if (what === 'restart') { const t = table; load(k); table = t; }
      else if (what === 'undo') { if (!past.length) return false; st = past.pop(); log.pop(); }
      else { const r = L.step(L.SCENARIOS[k], st, +arg); if (!r) return false; past.push(st); log.push(+arg); st = r; }
    });
  });

  register('x1_1-blocks', root => {
    const INPUTS = [[1, 2, 3, 4], [5, 3, 1], []];
    const show = v => (Array.isArray(v) ? `[${v.join(', ')}]` : String(v));
    const kind = { 'List Nat': 'a list of numbers', Nat: 'one number', Bool: 'a truth value' };
    let pipe = ['evens'], input = 0;
    mount(root, () => {
      const bad = L.misfit(pipe), good = bad < 0 ? pipe : pipe.slice(0, bad);
      let v = INPUTS[input];
      const rows = [`<tr><td>input</td><td><code>List Nat</code></td><td>${show(v)}</td></tr>`];
      pipe.forEach((b, i) => {
        const remove = button(`${b} ✕`, null, `data-act="drop:${i}" aria-label="remove ${b}, step ${i + 1}"`);
        if (i < good.length) { v = L.BLOCKS[b].run(v); rows.push(`<tr><td>${remove} <small>${L.BLOCKS[b].says}</small></td><td><code>${L.BLOCKS[b].to}</code></td><td>${show(v)}</td></tr>`); }
        else rows.push(`<tr><td>${remove}</td><td class="clash">${i === bad ? 'does not fit' : '–'}</td><td></td></tr>`);
      });
      const expr = [...pipe].reverse().join(' ∘ ') || 'nothing yet', end = pipe.length ? L.BLOCKS[pipe.at(-1)].to : 'List Nat';
      const notes = [];
      if (!pipe.length) notes.push('An empty pipeline hands its input on unchanged. Add a block.');
      else if (bad >= 0) notes.push(verdict(false, `<code>${pipe[bad]}</code> wants ${kind[L.BLOCKS[pipe[bad]].from]}, but ${bad ? `<code>${pipe[bad - 1]}</code> hands over ${kind[L.BLOCKS[pipe[bad - 1]].to]}` : 'the input is a list of numbers'}. The types alone show this. You do not need to know how the blocks work, and nothing has to run.`));
      else {
        notes.push(verdict(true, `Everything fits, so this is one new block of type <code>List Nat → ${end}</code>. You could put it in the box with the others.`));
        const idle = L.idle(pipe);
        if (idle.length) notes.push(`On all ${L.LISTS.length} test lists, ${idle.length > 1 ? 'any one of these blocks' : 'this block'} could be left out without changing the final result: ${idle.map(i => `<code>${pipe[i]}</code>`).join(', ')}. Can you explain why?`);
      }
      const goals = L.GOALS.map(g => { const hit = L.samePipe(pipe, g.pipe); return `<li>${hit ? '<span class="ok">✓</span>' : '○'} ${g.text}${hit ? (pipe.join() === g.pipe.join() ? '' : ' <em>(found in a different way than the obvious one)</em>') : ''}</li>`; });
      return `<h4>Build it from blocks</h4>
<p>Data flows from top to bottom. Add blocks at the bottom, and remove any of them by clicking it in the table. You never see the inside of a block, only its type and one line about what it does.</p>
<div class="bar"><span>Add:</span>${Object.entries(L.BLOCKS).map(([n, b]) => `<button data-act="add:${n}" title="${b.says}">${n} <small>${b.from} → ${b.to}</small></button>`).join('')}</div>
<div class="bar"><span>Input:</span>${INPUTS.map((x, i) => button(show(x), i === input, `data-act="in:${i}"`)).join('')}${button('Clear', null, 'data-act="clear"')}</div>
<div class="table"><table><tr><th>Step</th><th>Type</th><th>Value</th></tr>${rows.join('')}</table></div>
<p>In Lean: <code>${expr}</code></p>
<div aria-live="polite">${notes.map(n => `<p>${n}</p>`).join('')}</div>
<p><b>Can you build these?</b> The check compares results on ${L.LISTS.length} short lists.</p><ul class="checks">${goals.join('')}</ul>`;
    }, d => {
      const [what, arg] = d.act.split(':');
      if (what === 'add') { if (pipe.length >= 8) return false; pipe.push(arg); }
      else if (what === 'drop') pipe.splice(+arg, 1);
      else if (what === 'in') input = +arg;
      else pipe = [];
    });
  });

  register('x1_1-forget', root => {
    let keep = ['text', 'time', 'answers', 'type'];
    mount(root, () => {
      const gs = L.groups(keep), forgotten = Object.keys(L.DETAILS).filter(d => !keep.includes(d));
      const notes = [];
      if (!forgotten.length) notes.push('You look at every detail, so all eight programs are different.');
      else if (keep.includes('text')) notes.push('As long as you look at the text, all eight stay different. Forgetting the other details gains nothing, because here each text belongs to only one program.');
      else if (!keep.length) notes.push('You have forgotten everything. All eight are the same thing now: “a program”. That is as abstract as it gets, and no question about them can be answered any more.');
      else if (keep.includes('answers')) notes.push(keep.includes('time') ? 'Two programs are now the same if they give the same answers and neither is much slower. This is the view of someone who writes a library.' : 'Two programs are now the same if they give the same answers. This is the view of mathematics: a function is determined by its values.' + (keep.includes('type') ? '' : ' Leaving out the type made no difference, because the answers already show whether they are numbers or truth values.'));
      else notes.push(keep.includes('type') ? `Only the ${keep.includes('time') ? 'type and the running time are' : 'type is'} left. n + n and n * n are now “the same”, although they compute different things. This is what a type checker sees${keep.includes('time') ? ', plus a clock' : ''}.` : 'Only the running time is left. This is the view of a complexity estimate: it does not matter what is computed, only how the cost grows.');
      return `<h4>Forget a detail, and things become the same</h4>
<p>Eight programs that take a number n. Choose which details you look at. Programs that agree on all of them land in the same box.</p>
<div class="bar"><span>I look at:</span>${Object.entries(L.DETAILS).map(([d, n]) => button(n, keep.includes(d), `data-act="${d}"`)).join('')}</div>
<p><b>${gs.length} different ${gs.length === 1 ? 'thing' : 'things'}</b></p>
<div style="display:grid;grid-template-columns:repeat(auto-fill,minmax(14rem,1fr));gap:.6rem">${gs.map(g => `<div style="border:1px solid var(--line);border-radius:8px;padding:.4rem .7rem;background:var(--bg)">${g.map(i => `<div style="margin:.25rem 0"><code>${L.PROGRAMS[i].text}</code></div>`).join('')}<small>${keep.filter(d => d === 'time' || d === 'type').map(d => (d === 'time' ? `time: ${L.PROGRAMS[g[0]].time}` : L.PROGRAMS[g[0]].type)).join(' · ')}</small></div>`).join('')}</div>
<div aria-live="polite">${notes.map(n => `<p>${n}</p>`).join('')}</div>
<p><b>Which questions can you still answer, if you see only the boxes and not what is inside?</b></p>
<ul class="checks">${Object.entries(L.QUESTIONS).map(([d, q]) => `<li>${verdict(L.answerable(keep, d), q)}</li>`).join('')}</ul>`;
    }, d => { keep = Object.keys(L.DETAILS).filter(x => (x === d.act) !== keep.includes(x)); });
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
