# How to write a chapter

Read `content/I/2.1.md` first, all of it, with its Lean files. It is the approved model for tone, structure and markup (markup is listed in `README.md`).

## The reader

A computer science undergraduate working through Milewski's lectures. Knows naive set theory and has used Lean 4, but never formally studied ZFC, type theory, lambda calculus or abstract algebra. English may be a second language. Has seen the lecture and comes here because it was not clear, and returns later to refresh. The reader gets lost when (a) a word could be meant set-theoretically or categorically, and (b) the lecture *asserts* something and moves on.

## The explanation standard

This matters more than anything else. For **every** term, notation and claim, answer:

1. **What is it?** A plain sentence, then the precise definition.
2. **How does it differ from its neighbours?** Can they coincide? When exactly? Show a case where they agree and one where they differ.
3. **Why do we need both?** What would break or become unsayable with only one of them?
4. **Show me.** A small concrete example, worked through step by step, before or right after the abstract statement.

Go through the transcript and list every place where Milewski asserts something, says "right?" and moves on, uses a term without defining it, or relies on the students already knowing. Each needs unpacking. Example (6.2, 6:00): "the opposite of inlining is refactoring". The chapter must show an expression, name it, replace it, show both directions as reading one equation left-to-right or right-to-left, show an impure function where this changes the program, and say why purity makes it safe.

Never write "clearly", "obviously", "simply", or "it is easy to see". Introduce notation before use. If a term comes from an earlier lecture, remind the reader in half a sentence.

## Coverage

Everything in the lecture appears: every idea, example, analogy, aside and student question. Do not choose highlights. Mark moments with `@[m:ss]` and check them against the transcript. The captions are automatic and contain errors ("hospital" is "Haskell"), so reconstruct what was said. Quote sparingly and only what was really said. Where he is imprecise or wrong, say so fairly in a `::: fine` box. Do not make claims about a lecture without checking its transcript.

## Other rules

- **Two languages.** Orange `[[s:…]]` for elements, blue `[[c:…]]` for arrows. Say which one a definition uses. In proofs, mark where it switches. Correspondences between the two are theorems, never definitions.
- **Lean, not Haskell.** Translate the lecture's Haskell into Lean. Show Haskell notation only where the reader needs it to follow the board, with the Lean next to it. No Mathlib. All Lean on the page comes from compiled files via regions; ```` ```lean sketch ```` only for code that is wrong or incomplete on purpose. Explain Lean features the first time they appear.
- **Exercises** (about 15 to 25) must earn their place: each targets one specific understanding, visualises something, or connects two ideas. Mix kinds (counting, sorting, construction, proof, diagram, Lean, find-the-mistake, computer science). No two test the same thing. Every one has a full solution that explains *why*, and usually a hint; Lean ones also a `::: hint for Lean`. Work each solution through independently before writing it.
- **Interactive parts**: 2 to 4 per chapter, each showing something prose cannot. They must respond to what the reader does and explain the state it is in, for every reachable state. Usable by keyboard, on a phone, and in dark mode.
- **Style**: short sentences, plain words, no hype, British spelling. Background goes in `::: primer`.
- End with "What to remember", including a table of the distinctions made in the chapter.

## Three parts

Parts I, II and III each number their lectures from 1.1. The key of a lecture is `P/X.Y`, such as `II/3.1`.

- In the text, "Lecture 3.1" without a part means the same part. A lecture of another part is written with its part: "Lecture I 3.1".
- Links are relative to the chapter: `[3.1](3.1.html)` in the same part, `[I 3.1](../I/3.1.html)` in another, `[glossary](../glossary.html)`. Glossary rows link in the same way.
- Later parts assume the earlier ones, but the reader may have forgotten them. Remind in half a sentence and link, as within a part. Do not explain again what an earlier part explains; if a notion returns in a more general form, say what is new and what the old form was a special case of.
- A term has one glossary row, in the chapter that defines it. A later chapter gets its own row only if the meaning is extended.
- When a chapter keeps a promise made in an earlier one ("we return to this later"), add the link there.

## Files of chapter P/X.Y

| File | Rule |
|---|---|
| `content/P/X.Y.md` | the chapter |
| `src/widgets/P/X.Y.js` | its widgets, via `CatsUI.register(name, make)`; names start with the lecture number, such as `x3_1-order`. Put pure logic on `window.CatsLogicX_Y`. The generic widgets `hats` and `category` in `src/widgets.js` can be reused. |
| `test/P/X.Y.test.mjs` | tests for that logic, in the style of `test/logic.test.mjs` |
| `lean/Cats/P/LX_Y/{Defs,Exercises,Solutions}.lean` | in namespace `Cats.P.LX_Y`; only `Exercises` may contain `sorry` |
| `content/glossary/P/X.Y.md` | rows for new terms: same four columns as `content/glossary.md`, no header |

Do not edit shared files (`src/*.js`, `src/style.css`, `build.mjs`, `lean/Cats.lean`, `lean/Cats/*.lean`, other chapters). Do not commit.

Check your work with `ONLY=P/X.Y OUT=<temporary directory> node build.mjs`, `node --test test/P/X.Y.test.mjs`, and in `lean/`: `lake build Cats.P.LX_Y.Solutions Cats.P.LX_Y.Exercises`. Look at the built page in a browser, in light and dark mode and at phone width, and operate every widget.
