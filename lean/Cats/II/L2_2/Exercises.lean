/-
Lecture II 2.2: EXERCISES. Replace each `sorry` with a proof.

A finished proof makes the "declaration uses `sorry`" warning disappear.

From `Cats/Limits.lean`, for a cone `π : Cone D l`:
  `π.app i`                 the projection to `D.obj i`
  `π.precomp f`             the cone with components `π.app i ⊚ f`
  `h : IsLimit π`           has `h.factor μ : ∃ f, π.precomp f = μ`
                            and `h.unique f g : π.precomp f = π.precomp g → f = g`
From `Defs.lean`:
  `square_at π u f`         `π.precomp (u ⊚ f) = (π.precomp u).precomp f`
  `natural_form α u`        `α.app ⟨c⟩ u = Cone.precomp (α.app ⟨l⟩ (𝟙 l)) u`
Useful in general:
  `NatTrans.ext`            two cones are equal if all components are
  `congrArg (fun μ => NatTrans.app μ i) h`   from equal cones to equal components at `i`
-/
import Cats.II.L2_2.Defs
namespace Cats.II.L2_2.Exercises
open Cats Cats.I.L2_1 Cats.II.L2_2

universe u v
variable {J : Type} [Category.{0, v} J] {C : Type u} [Category.{u, 0} C]

-- #region mediator_natural
/-- Write `⟨μ⟩` for the arrow that the limit gives for a cone `μ`. Then `⟨μ after f⟩ = ⟨μ⟩ ⊚ f`. -/
theorem mediator_natural {D : Functor J C} {l c c' : C} {π : Cone D l} (h : IsLimit π)
    (μ : Cone D c) (f : c' ⟶ c) (m : c ⟶ l) (n : c' ⟶ l)
    (hm : π.precomp m = μ) (hn : π.precomp n = μ.precomp f) : n = m ⊚ f := by
  sorry
-- #endregion

-- #region agree_at_id
/-- Two natural families that agree on one element agree everywhere. -/
theorem agree_at_id {D : Functor J C} {l : C} (α β : NatTrans (homTo l) (conesOver D))
    (h : α.app ⟨l⟩ (𝟙 l) = β.app ⟨l⟩ (𝟙 l)) {c : C} (u : c ⟶ l) :
    α.app ⟨c⟩ u = β.app ⟨c⟩ u := by
  sorry
-- #endregion

-- #region limit_of_natural
/-- A natural bijection makes `l` a limit. The limit cone is what `α` makes of the identity. -/
theorem limit_of_natural {D : Functor J C} {l : C} (α : NatTrans (homTo l) (conesOver D))
    (inj : ∀ c : C, Injective (α.app ⟨c⟩)) (surj : ∀ c : C, Surjective (α.app ⟨c⟩)) :
    IsLimit (α.app ⟨l⟩ (𝟙 l)) where
  factor {c} μ := by
    sorry
  unique {c} f g h := by
    sorry
-- #endregion

-- #region pairs
/-- The two components of a cone, as a natural family. -/
def conesToPairs (A B : C) : NatTrans (conesOver (pairDiagram A B)) (pairsInto A B) where
  app _ := fun (μ : Cone (pairDiagram A B) _) => (μ.app .i, μ.app .j)
  naturality f := by
    sorry

/-- Taking a pair apart after making a cone of it changes nothing. -/
theorem pair_back {A B c : C} (h : (c ⟶ A) × (c ⟶ B)) :
    (conesToPairs A B).app ⟨c⟩ (pairCone h.1 h.2) = h := by
  sorry

/-- And the other way round. -/
theorem cone_back {A B c : C} (μ : Cone (pairDiagram A B) c) :
    pairCone (μ.app .i) (μ.app .j) = μ := by
  sorry
-- #endregion

-- #region terminal_limit
/-- The limit of the empty diagram is a terminal object. -/
theorem terminal_limit (t : C) :
    IsLimit (emptyCone t) ↔ ∀ c : C, ∃ f : c ⟶ t, ∀ g : c ⟶ t, g = f := by
  sorry
-- #endregion

-- #region between_homs
/-- A natural family between arrows into `l` and arrows into `l'` is composition with one arrow. -/
theorem between_homs {l l' : C} (γ : NatTrans (homTo l) (homTo l')) {c : C} (u : c ⟶ l) :
    γ.app ⟨c⟩ u = Category.comp (Obj := C) (γ.app ⟨l⟩ (𝟙 l)) u := by
  sorry
-- #endregion

-- #region jointly_mono
/-- One mono among the projections is enough. -/
theorem one_mono_enough {D : Functor J C} {l : C} (π : Cone D l) (i : J)
    (hi : Mono (Obj := C) (A := l) (π.app i)) : JointlyMono π := by
  sorry

/-- The wall of `k`, without the identity that Lean's square contains. -/
theorem wall {D : Functor J C} {l : C} (π : Cone D l) {i j : J} (k : i ⟶ j) :
    Category.comp (A := l) (D.map k) (π.app i) = π.app j :=
  (π.naturality k).trans (Category.comp_id (Obj := C) (A := l) (π.app j))

/-- If the later projection is mono, so is the earlier one. -/
theorem earlier_mono {D : Functor J C} {l : C} (π : Cone D l) {i j : J} (k : i ⟶ j)
    (hj : Mono (Obj := C) (A := l) (π.app j)) : Mono (Obj := C) (A := l) (π.app i) := by
  sorry
-- #endregion

end Cats.II.L2_2.Exercises
