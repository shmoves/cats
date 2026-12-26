/-
Lecture III 2.2: EXERCISES. Replace each `sorry` with a proof or a definition.

Open the `lean/` folder in an editor with Lean support, or run `lake build` in it.
A finished exercise makes the "declaration uses `sorry`" warning disappear.

From `Defs.lean` and the shared files:
  `β.vcomp α`          the dot β above the dot α, on one string
  `β.hcomp α`          the dot β to the left of the dot α, on two strings
  `whiskerLeft G α`    `G ⋆ α`: the dot α, with the bare string G on its left
  `whiskerRight β F`   `β ⋆ F`: the dot β, with the bare string F on its right
  `slide β α`          the two heights of β and α give the same
  `vcomp_assoc`        `(γ.vcomp β).vcomp α = γ.vcomp (β.vcomp α)`
  `M.η`, `M.μ`         unit and multiplication of `M : MonadOn T`

Tactics and facts that are enough for this file:
  `NatTrans.ext fun a => …`   two natural transformations are equal if all components are
  `rw [← h]`                  use the equation `h` from right to left
  `show …`                    write the goal in another form that is equal by computation
  `congrArg f h`              from `h : x = y` get `f x = f y`
-/
import Cats.III.L2_2.Defs
namespace Cats.III.L2_2.Exercises
open Cats Cats.I.L9_2 Cats.III.L2_1 Cats.III.L2_2
open Cats.I.L10_1 (MonadOn)
open Cats.II.L5_2 (HomAdjunction)
open Cats.II.L6_1 (times power)

universe u₁ v₁ u₂ v₂ u₃ v₃

variable {C : Type u₁} [Category.{u₁, v₁} C] {D : Type u₂} [Category.{u₂, v₂} D]
  {E : Type u₃} [Category.{u₃, v₃} E]

/-! ### Whiskers -/

-- #region whisker_rules
theorem whiskerLeft_vcomp (G : Functor D E) {F F' F'' : Functor C D}
    (α' : NatTrans F' F'') (α : NatTrans F F') :
    whiskerLeft G (α'.vcomp α) = (whiskerLeft G α').vcomp (whiskerLeft G α) := by
  sorry

theorem whiskerRight_vcomp {G G' G'' : Functor D E} (β' : NatTrans G' G'') (β : NatTrans G G')
    (F : Functor C D) :
    whiskerRight (β'.vcomp β) F = (whiskerRight β' F).vcomp (whiskerRight β F) := by
  sorry

theorem whiskerLeft_id (G : Functor D E) (F : Functor C D) :
    whiskerLeft G (NatTrans.id F) = NatTrans.id (G.comp F) := by
  sorry
-- #endregion

/-! ### Interchange, by moving dots -/

-- #region interchange_by_sliding
/-- Use `slide`, `vcomp_assoc` and the rules for whiskers. No components, no naturality squares. -/
theorem interchange_by_sliding {G G' G'' : Functor D E} {F F' F'' : Functor C D}
    (β' : NatTrans G' G'') (β : NatTrans G G') (α' : NatTrans F' F'') (α : NatTrans F F') :
    (β'.hcomp α').vcomp (β.hcomp α) = (β'.vcomp β).hcomp (α'.vcomp α) := by
  sorry
-- #endregion

/-! ### Two steps with a cost -/

-- #region costs
theorem costs_slide (f g : Nat → Nat × Nat) (x y n : Nat) :
    costLeft f (costRight g ((x, y), n)) = costRight g (costLeft f ((x, y), n)) := by
  sorry
-- #endregion

/-! ### Stubs -/

-- #region one_unit
theorem one_unit {T : Functor C C} (μ : NatTrans (T.comp T) T) (η η' : NatTrans (Functor.id C) T)
    (left : μ.vcomp (whiskerRight η T) = NatTrans.id T)
    (right : μ.vcomp (whiskerLeft T η') = NatTrans.id T) : η = η' := by
  sorry
-- #endregion

/-! ### Every picture is a comb -/

-- #region comb
theorem comb_append {A : Type} (op : A → A → A) (e : A)
    (assoc : ∀ x y z, op (op x y) z = op x (op y z)) (left : ∀ x, op e x = x) (xs ys : List A) :
    comb op e (xs ++ ys) = op (comb op e xs) (comb op e ys) := by
  sorry

theorem top_eq_comb {A : Type} (op : A → A → A) (e : A)
    (assoc : ∀ x y z, op (op x y) z = op x (op y z)) (left : ∀ x, op e x = x)
    (right : ∀ x, op x e = x) (t : Tree A) : t.top op e = comb op e t.bottom := by
  sorry
-- #endregion

/-! ### A dot that respects the monads -/

-- #region monad_map
theorem toList_unit (A : Type) (x : A) : toList.app A (some x) = [x] := by
  sorry

theorem toList_mult : toList.vcomp flatO = flat.vcomp (toList.hcomp toList) := by
  sorry

theorem first_mult : first.vcomp flat ≠ flatO.vcomp (first.hcomp first) := by
  sorry
-- #endregion

/-! ### Currying -/

-- #region curry_adjunction
/-- `A × S → B` against `A → (S → B)`, with both naturality conditions. -/
def curryHom (S : Type) : HomAdjunction (times S) (power S) where
  φ f := sorry
  ψ g := sorry
  ψ_φ _ := sorry
  φ_ψ _ := sorry
  target _ _ := sorry
  source _ _ := sorry
-- #endregion

end Cats.III.L2_2.Exercises
