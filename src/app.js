// Theme, hidden solutions, self-ratings and the review list.
(() => {
  const store = {
    get(k, d) { try { return JSON.parse(localStorage.getItem('cats:' + k)) ?? d; } catch { return d; } },
    set(k, v) { try { localStorage.setItem('cats:' + k, JSON.stringify(v)); return true; } catch { return false; } },
  };

  document.getElementById('theme').addEventListener('click', () => {
    const el = document.documentElement;
    const dark = el.dataset.theme ? el.dataset.theme === 'dark' : matchMedia('(prefers-color-scheme: dark)').matches;
    el.dataset.theme = dark ? 'light' : 'dark';
    try { localStorage.setItem('cats:theme', el.dataset.theme); } catch {}
  });

  for (const sol of document.querySelectorAll('.solution')) {
    const button = sol.querySelector('.reveal'), body = sol.querySelector('.solution-body');
    button.setAttribute('aria-expanded', 'false');
    button.addEventListener('click', () => {
      const hidden = sol.classList.toggle('hidden');
      body.inert = hidden;
      button.textContent = hidden ? 'Show solution' : 'Hide';
      button.setAttribute('aria-expanded', String(!hidden));
    });
  }

  // Review schedule: "not yet" and "shaky" return soon; every further "solid" doubles the wait.
  const DAY = 864e5;
  const progress = store.get('progress', {});
  // Before there were three courses, ratings were saved as "2.1/name". They belong to the first course.
  for (const key of Object.keys(progress).filter(k => /^\d/.test(k))) {
    progress['I/' + key] ??= progress[key];
    delete progress[key];
  }
  const show = (box, p) => {
    for (const b of box.querySelectorAll('button')) b.setAttribute('aria-pressed', String(p?.rating === b.dataset.rate));
    box.querySelector('output').textContent = p ? `Review again on ${new Date(p.due).toLocaleDateString()}` : '';
  };
  for (const ex of document.querySelectorAll('[data-ex]')) {
    const key = ex.dataset.ex, box = ex.querySelector('.rate');
    show(box, progress[key]);
    box.addEventListener('click', e => {
      const rating = e.target.dataset?.rate;
      if (!rating) return;
      const old = progress[key], now = Date.now();
      // Clicking "Solid" twice in one sitting must not push the review further away.
      const days = rating === 'again' ? 1 : rating === 'shaky' ? 3
        : old?.rating !== 'solid' ? 7 : now >= old.due ? Math.min(old.days * 2, 180) : old.days;
      progress[key] = { rating, days, due: rating === 'solid' && old?.rating === 'solid' && now < old.due ? old.due : now + days * DAY };
      show(box, progress[key]);
      if (!store.set('progress', progress)) box.querySelector('output').textContent = 'Your browser did not let this page save your progress.';
    });
  }

  const due = document.getElementById('due');
  if (due) {
    const list = window.CATS_EXERCISES.filter(e => progress[e.key]?.due <= Date.now());
    const done = window.CATS_EXERCISES.filter(e => progress[e.key]).length;
    due.innerHTML = list.length
      ? `<h2>Due for review</h2><ul>${list.map(e => `<li><a href="${e.url}">${e.title}</a></li>`).join('')}</ul>`
      : done ? `<p>You have rated ${done} of ${window.CATS_EXERCISES.length} exercises. Nothing is due for review today.</p>` : '';
    if (location.protocol === 'file:') due.insertAdjacentHTML('beforeend', '<p>You opened this page as a file, and some browsers (Firefox among them) then keep progress separately for each page. Run <code>npm start</code> to have reviews show up here.</p>');
  }
})();
