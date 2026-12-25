# Glossary: one word, two languages

Orange words belong to the language of [[s:sets and elements]], blue ones to the language of [[c:categories and arrows]]. When a lecture uses a word that appears in both columns, check which meaning is in play.

| Word | With elements (sets, types) | Without elements (any category) | In Lean |
|---|---|---|---|
| [[s:set]] / [[c:object]] | A collection determined by its elements. | A point with no visible inside. Known only through its arrows. | `A : Type`, or `A : Obj` |
| [[c:Set]] | (not a set, but the collection of all of them) | The category with sets as objects and functions as arrows. | the instance `typeCategory` is the analogue for `Type` |
| [[s:element]] | $x \in A$ | No direct meaning. Lecture 2.2 describes a replacement, using arrows from a one-element set. | `x : A` |
| [[s:relation]] | Any subset of $A \times B$. | (needs more definitions) | `A → B → Prop` |
| [[s:function]] / [[c:morphism]], arrow | A total, single-valued relation with a declared codomain. | A primitive notion: something with a source and a target that can be composed. It need not be a function. | `f : A → B` / `f : A ⟶ B` |
| domain, codomain | The sets a function goes from and to. | The source and target object of an arrow. | the two sides of `→` |
| [[s:image]] | The values that actually occur; a subset of the codomain. | (has a categorical version, not part of this course) | `{ y // ∃ x, f x = y }` |
| [[s:fibre]] over $y$ | All $x$ with $f(x) = y$. | (has a categorical version, not part of this course) | `{ x // f x = y }` |
| identity | The function $x \mapsto x$. | The arrow $\mathrm{id}_A$ with $f \circ \mathrm{id}_A = f$ and $\mathrm{id}_A \circ g = g$. | `fun x => x` / `𝟙 A` |
| composition $g \circ f$ | $x \mapsto g(f(x))$ | Given by the category; must be associative. | `g ∘ f` / `g ⊚ f` |
| [[s:bijective]] / [[c:isomorphism]] | Injective and surjective. | Has a two-sided inverse. In $\mathbf{Set}$: the same as bijective. | `IsIso f` |
| [[s:injective]] / [[c:monomorphism]] | Different inputs give different outputs. | Can be cancelled on the left. In $\mathbf{Set}$: the same as injective. | `Injective f` / `Mono f` |
| [[s:surjective]] / [[c:epimorphism]] | Every element of the codomain is hit. | Can be cancelled on the right. In $\mathbf{Set}$: the same as surjective. | `Surjective f` / `Epi f` |
| [[c:section]] | Picks one element from every fibre. | A right inverse: $s$ with $f \circ s = \mathrm{id}$. | see `split_epi` |
| equal / isomorphic | Same elements / can be matched one-to-one. | Equality of objects is rarely useful; isomorphism is the notion of sameness. | `A = B` / an `IsIso` arrow |
| pure, total | Same input gives same output with no effects; every input has an output. | (properties that make programs behave like arrows of $\mathbf{Set}$) | the default for `def` |
