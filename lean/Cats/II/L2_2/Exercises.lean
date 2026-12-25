/-
Lecture II 2.2: EXERCISES. Replace each `sorry` with a proof.

A finished proof makes the "declaration uses `sorry`" warning disappear.

From `Cats/Limits.lean`, for a cone `π : Cone D l`:
  `π.precomp f`             the cone `π · f`, with legs `leg π i ⊚ f`
  `h : IsLimit π`           has `h.factor μ : ∃ f, π.precomp f = μ`
                            and `h.unique f g : π.precomp f = π.precomp g → f = g`
From Lecture 1.2:
  `leg π i`                 the projection to `D.obj i`, the same arrow as `π.app i`
  `triangle π k`            the wall `D.map k ⊚ leg π i = leg π j`, for `k : i ⟶ j`
  `choose A B`, `candidate p q`   the diagram that picks `A` and `B`; the cone with legs `p` and `q`
  `IsTerminal t`            from every object there is an arrow to `t`, and any two are equal
From Lecture 2.1:
  `cones D`                 the functor of cones over `D`
From `Defs.lean`:
  `square_at π u f`         `π.precomp (u ⊚ f) = (π.precomp u).precomp f`
  `natural_form α u`        `α.app ⟨c⟩ u = Cone.precomp (α.app ⟨l⟩ (𝟙 l)) u`
Useful in general:
  `NatTrans.ext`            two cones are equal if all components are
  `congrArg (fun μ => NatTrans.app μ i) h`   from equal cones to equal components at `i`
-/
import Cats.II.L2_2.Defs
namespace Cats.II.L2_2.Exercises
open Cats Cats.I.L2_1 Cats.II.L1_2 Cats.II.L2_1 Cats.II.L2_2

universe u v
variable {J : Type} [Category.{0, v} J] {C : Type u} [Category.{u, 0} C]

-- #region mediator_natural
/-- Write `⟨μ⟩` for the arrow that the limit gives for a cone `μ`. Then `⟨μ · f⟩ = ⟨μ⟩ ⊚ f`. -/
theorem mediator_natural {D : Functor J C} {l c c' : C} {π : Cone D l} (h : IsLimit π)
    (μ : Cone D c) (f : c' ⟶ c) (m : c ⟶ l) (n : c' ⟶ l)
    (hm : π.precomp m = μ) (hn : π.precomp n = μ.precomp f) : n = m ⊚ f := by
  sorry
-- #endregion

-- #region agree_at_id
/-- Two natural families that agree on one element agree everywhere. -/
theorem agree_at_id {D : Functor J C} {l : C} (α β : NatTrans (homTo l) (cones D))
    (h : α.app ⟨l⟩ (𝟙 l) = β.app ⟨l⟩ (𝟙 l)) {c : C} (u : c ⟶ l) :
    α.app ⟨c⟩ u = β.app ⟨c⟩ u := by
  sorry
-- #endregion

-- #region limit_of_natural
/-- A natural bijection makes `l` a limit. The limit cone is what `α` makes of the identity. -/
theorem limit_of_natural {D : Functor J C} {l : C} (α : NatTrans (homTo l) (cones D))
    (inj : ∀ c : C, Injective (α.app ⟨c⟩)) (surj : ∀ c : C, Surjective (α.app ⟨c⟩)) :
    IsLimit (α.app ⟨l⟩ (𝟙 l)) where
  factor {c} μ := by
    sorry
  unique {c} f g h := by
    sorry
-- #endregion

-- #region pairs
/-- The two components of a cone, as a natural family. -/
def conesToPairs (A B : C) : NatTrans (cones (choose A B)) (pairsInto A B) where
  app _ := fun (μ : Cone (choose A B) _) => (leg μ .one, leg μ .two)
  naturality f := by
    sorry

/-- Taking a pair apart after making a cone of it changes nothing. -/
theorem pair_back {A B c : C} (h : (c ⟶ A) × (c ⟶ B)) :
    (conesToPairs A B).app ⟨c⟩ (candidate h.1 h.2) = h := by
  sorry

/-- And the other way round. -/
theorem cone_back {A B c : C} (μ : Cone (choose A B) c) :
    candidate (leg μ .one) (leg μ .two) = μ := by
  sorry
-- #endregion

-- #region terminal_limit
/-- The limit of the empty diagram is a terminal object. -/
theorem terminal_limit (t : C) :
    IsLimit (emptyCone t) ↔ IsTerminal t := by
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
    (hi : Mono (leg π i)) : JointlyMono π := by
  sorry

/-- If the later projection is mono, so is the earlier one. -/
theorem earlier_mono {D : Functor J C} {l : C} (π : Cone D l) {i j : J} (k : i ⟶ j)
    (hj : Mono (leg π j)) : Mono (leg π i) := by
  sorry
-- #endregion

end Cats.II.L2_2.Exercises
