# Cats

An interactive companion to Bartosz Milewski's [Category Theory I](https://www.youtube.com/playlist?list=PLbgaMIhjbmEnaH_LTkxLI7FMa2HsnawM_) lectures, for computer scientists. It keeps the language of sets (elements) apart from the language of categories (arrows), and uses Lean 4 for code.

Written so far: Lectures 1.1 to 10.2.

## Read it

```sh
npm install   # once
npm start     # builds, then serves http://localhost:4321
```

After the install, no internet is needed (except for the video links). You can also open `dist/index.html` directly after `npm run build`, but then some browsers do not share your exercise progress between pages.

## Do the Lean exercises

Open the `lean/` folder in an editor with Lean 4 support and replace the `sorry`s in `Cats/L2_1/Exercises.lean`, or in the folder of another lecture. Solutions are in `Solutions.lean` next to it. `lake build` in `lean/` checks everything. There is no Mathlib dependency; all definitions are in this repository.

## Layout

| Path | What |
|---|---|
| `content/*.md` | One file per lecture. `AUTHORING.md` says how they are written |
| `content/glossary.md`, `content/glossary/` | Glossary: introduction and 2.1, then one file of rows per lecture |
| `content/lectures.json`, `content/parts.json` | List of lectures and the parts they belong to |
| `lean/Cats/` | Definitions, exercises, solutions |
| `src/` | Styles, page script, interactive parts (shared in `widgets.js`, per lecture in `widgets/`) |
| `build.mjs`, `serve.mjs` | Generator and local server |
| `test/` | Tests for the maths behind the interactive parts (`npm test`) |

## Markup in `content/`

Ordinary Markdown with `$math$`, plus:

- `[[s:element]]`, `[[c:object]]`: a word in set-theory or category-theory colour
- `@[12:30]`: link to that moment of the lecture
- `::: set`, `cat`, `trap`, `cs`, `fine`, `say`, `primer`: boxes; `:::: pair` puts two side by side
- `:::: exercise id=… level=1|2|3 kind="…" title="…"` containing `::: hint` and `::: solution`
- ```` ```lean file=L2_1/Defs.lean#epi ````: shows the part between `-- #region epi` and `-- #endregion`, so code on the page is code that compiles
- ```` ```diagram ```` and ```` ```widget name ````: see `content/2.1.md` for examples

The build fails on broken internal links, duplicate ids, invalid math and missing Lean regions.
