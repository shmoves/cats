# Cats

An interactive companion to Bartosz Milewski's lectures [Category Theory I](https://www.youtube.com/playlist?list=PLbgaMIhjbmEnaH_LTkxLI7FMa2HsnawM_), [II](https://www.youtube.com/playlist?list=PLbgaMIhjbmElia1eCEZNvsVscFef9m0dm) and [III](https://www.youtube.com/playlist?list=PLbgaMIhjbmEn64WVX4B08B4h2rOtueWIL), for computer scientists. Read it at <https://shmoves.github.io/cats/>. It keeps the language of sets (elements) apart from the language of categories (arrows), and uses Lean 4 for code.

Written so far: all of parts I and II. Part III is listed with links to the videos. YouTube has no captions for II 4.2 to 9.2, so those chapters follow Milewski's book *Category Theory for Programmers* and his blog instead.

## Read it

```sh
npm install   # once
npm start     # builds, then serves http://localhost:4321
```

After the install, no internet is needed (except for the video links). You can also open `dist/index.html` directly after `npm run build`, but then some browsers do not share your exercise progress between pages.

## Do the Lean exercises

Open the `lean/` folder in an editor with Lean 4 support and replace the `sorry`s in `Cats/I/L2_1/Exercises.lean`, or in the folder of another lecture. Solutions are in `Solutions.lean` next to it. `lake build` in `lean/` checks everything. There is no Mathlib dependency; all definitions are in this repository.

## Layout

Each part numbers its lectures from 1.1, so everything that belongs to a lecture sits in a folder `I`, `II` or `III`. Below, `P/X.Y` stands for a part and a lecture, such as `II/3.1`.

| Path | What |
|---|---|
| `content/P/X.Y.md` | One chapter per lecture. `AUTHORING.md` says how they are written |
| `content/glossary.md`, `content/glossary/P/X.Y.md` | Glossary: introduction, then one file of rows per lecture |
| `content/courses.json` | The three parts with their topics, lectures, titles and videos. A lecture counts as written once its chapter file exists |
| `lean/Cats/` | Definitions shared by all parts; `P/LX_Y/` has the definitions, exercises and solutions of a lecture |
| `src/` | Styles, page script, interactive parts (shared in `widgets.js`, per lecture in `widgets/P/X.Y.js`) |
| `build.mjs`, `serve.mjs` | Generator and local server |
| `test/` | Tests for the maths behind the interactive parts (`npm test`) |

## Markup in `content/`

Ordinary Markdown with `$math$`, plus:

- `[[s:element]]`, `[[c:object]]`: a word in set-theory or category-theory colour
- `@[12:30]`: link to that moment of the lecture
- `::: set`, `cat`, `trap`, `cs`, `fine`, `say`, `primer`: boxes; `:::: pair` puts two side by side
- `:::: exercise id=… level=1|2|3 kind="…" title="…"` containing `::: hint` and `::: solution`
- ```` ```lean file=I/L2_1/Defs.lean#epi ````: shows the part between `-- #region epi` and `-- #endregion`, so code on the page is code that compiles
- ```` ```diagram ```` and ```` ```widget name ````: see `content/I/2.1.md` for examples
- ```` ```strings ````: a string diagram; `AUTHORING.md` describes the language

The build fails on broken internal links, duplicate ids, invalid math and missing Lean regions.
