/-
Lecture 5.1: EXERCISES. Replace each `sorry` with a proof or a definition.

Notation:  `A ⟶ B` arrow (\hom)   `g ⊚ f` g after f (\oo)   `𝟙 A` identity (\b1)
           `A ⊕ B` sum type (\oplus)

New here:
  `cases s with | inl a => … | inr b => …`   split a proof by how `s` was built
  `cases h` on an impossible equation such as `h : Sum.inl a = Sum.inr b` finishes the goal
  `h.exists_med C' i' j'`, `h.unique C' m₁ m₂ …`  use `h : IsCoproduct i j`
-/
import Cats.I.L5_1.Defs
namespace Cats.I.L5_1.Exercises
open Cats Cats.I.L2_1 Cats.I.L5_1

universe u v
variable {Obj : Type u} [Category.{u, v} Obj]

/-! ### Sums of types: elements allowed -/

-- #region sum_isCoproduct
/-- Lean's sum type is a coproduct in the category of types. `copair` is in `Defs.lean`. -/
theorem sum_isCoproduct (A B : Type) :
    IsCoproduct (Obj := Type) (C := A ⊕ B) Sum.inl Sum.inr where
  exists_med C' i' j' := by
    sorry
  unique C' m₁ m₂ hi hj := by
    sorry
-- #endregion

-- #region merged_fails
/-- `Bool`, used twice without a tag, is not a coproduct of `Bool` and `Bool`. -/
theorem merged_fails :
    ¬ IsCoproduct (Obj := Type) (C := Bool) (fun b : Bool => b) (fun b : Bool => b) := by
  sorry
-- #endregion

/-! ### Any category: no elements available -/

-- #region coproduct_unique
theorem coproduct_unique {A B C D : Obj} {i : A ⟶ C} {j : B ⟶ C} {k : A ⟶ D} {l : B ⟶ D}
    (hC : IsCoproduct i j) (hD : IsCoproduct k l) :
    ∃ u : C ⟶ D, IsIso u ∧ u ⊚ i = k ∧ u ⊚ j = l := by
  sorry
-- #endregion

-- #region fusion
/-- h ∘ [f, g] = [h ∘ f, h ∘ g] -/
theorem fusion {A B C D E : Obj} {i : A ⟶ C} {j : B ⟶ C} (hC : IsCoproduct i j)
    (f : A ⟶ D) (g : B ⟶ D) (h : D ⟶ E) (m : C ⟶ D) (n : C ⟶ E)
    (mi : m ⊚ i = f) (mj : m ⊚ j = g)              -- m is [f, g]
    (ni : n ⊚ i = h ⊚ f) (nj : n ⊚ j = h ⊚ g) :    -- n is [h ∘ f, h ∘ g]
    h ⊚ m = n := by
  sorry
-- #endregion

-- #region injection_mono
/-- If there is any arrow `t : B ⟶ A` at all, the injection `i` is mono. -/
theorem injection_mono {A B C : Obj} {i : A ⟶ C} {j : B ⟶ C}
    (hC : IsCoproduct i j) (t : B ⟶ A) : Mono i := by
  sorry
-- #endregion

/-! ### Subsets, null, and tags -/

-- #region union_isCoproduct
/-- In the category of subsets of `X`, the plain union is a coproduct. -/
theorem union_isCoproduct {X : Type} (S T : Subset X) :
    IsCoproduct (inUnionLeft S T) (inUnionRight S T) where
  exists_med C' i' j' := by
    sorry
  unique C' m₁ m₂ hi hj := by
    sorry
-- #endregion

-- #region flatten_loses
/-- No function can undo `flatten`. -/
theorem flatten_loses {A : Type} :
    ¬ ∃ g : Option A → Option (Option A), ∀ s, g (flatten s) = s := by
  sorry
-- #endregion

-- #region tagged_iso
def toTagged {A B : Type} : A ⊕ B → Tagged A B :=
  sorry

def fromTagged {A B : Type} : Tagged A B → A ⊕ B :=
  sorry

theorem tagged_iso (A B : Type) : IsIso (Obj := Type) (toTagged (A := A) (B := B)) := by
  sorry
-- #endregion

end Cats.I.L5_1.Exercises
