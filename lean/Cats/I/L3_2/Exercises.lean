/-
Lecture 3.2: EXERCISES. Replace each `sorry` with a proof.

Open the `lean/` folder in VS Code (with the Lean 4 extension), or run `lake build` in it.
A finished proof makes the "declaration uses `sorry`" warning disappear.

Notation:  `A ⟶ B` arrow (\hom)   `g ⊚ f` g after f (\oo)   `𝟙 A` identity (\b1)

Tactics and terms that are enough for this file:
  `intro x`, `exact h`, `constructor`, `obtain ⟨x, hx⟩ := h`
  `funext a`           two functions are equal if they agree at every `a`
  `congrFun h a`       from `h : f = g` get `f a = g a`
  `congrArg Prod.snd h`  from an equation of pairs get the equation of second parts
  `Prod.ext h₁ h₂`     two pairs are equal if both parts are; `rfl` often does the first part
  `show …`             restate the goal in a form that means the same
-/
import Cats.I.L3_2.Defs
namespace Cats.I.L3_2.Exercises
open Cats Cats.I.L3_2

/-! ### Inclusion is a partial order -/

-- #region incl
theorem incl_refl {U : Type} (S : Sub U) : S.Incl S := by
  sorry

theorem incl_trans {U : Type} (S T V : Sub U) (h₁ : S.Incl T) (h₂ : T.Incl V) :
    S.Incl V := by
  sorry

/-- Useful: `funext x` for equality of functions, `propext` to get `p = q` from `p ↔ q`. -/
theorem incl_antisymm {U : Type} (S T : Sub U) (h₁ : S.Incl T) (h₂ : T.Incl S) :
    S = T := by
  sorry
-- #endregion

/-! ### Appending to the log so far, or returning your own message -/

-- #region extend
/-- Ordinary composition of the extended functions is the new composition.
Useful: `String.append_assoc : s₁ ++ s₂ ++ s₃ = s₁ ++ (s₂ ++ s₃)`. -/
theorem extend_compose {A B C : Type} (f : A → B × String) (g : B → C × String) :
    extend (compose f g) = extend g ∘ extend f := by
  sorry

/-- Nothing is lost by extending: start with an empty log to get `f` back.
Useful: `String.empty_append : "" ++ s = s`. -/
theorem extend_empty {A B : Type} (f : A → B × String) (a : A) :
    extend f (a, "") = f a := by
  sorry
-- #endregion

/-! ### The laws of the category need the laws of the monoid -/

-- #region needed
/-- If the recipe is associative, then so is the operation on logs.
Useful: feed in functions `Unit → Unit × M` that log a fixed message. -/
theorem assoc_needed {M : Type} (op : M → M → M)
    (h : ∀ (k g f : Unit → Unit × M),
      wcomp op (wcomp op k g) f = wcomp op k (wcomp op g f)) :
    ∀ x y z, op (op x y) z = op x (op y z) := by
  sorry

/-- If some function is an identity for the recipe, then its message is a unit. -/
theorem unit_needed {M : Type} (op : M → M → M) (i : Unit → Unit × M)
    (hl : ∀ f : Unit → Unit × M, wcomp op i f = f)
    (hr : ∀ f : Unit → Unit × M, wcomp op f i = f) :
    ∀ x, op x (i ()).2 = x ∧ op (i ()).2 x = x := by
  sorry
-- #endregion

/-! ### Ordinary functions inside the new category -/

-- #region quiet
theorem quiet_id (A : Type) : quiet (fun a : A => a) = Category.id (Obj := Writer String) A := by
  sorry

theorem quiet_comp {A B C : Type} (g : B → C) (f : A → B) :
    quiet (fun a => g (f a)) = quiet g ⊚ quiet f := by
  sorry
-- #endregion

/-! ### What has been said cannot be unsaid -/

-- #region not_iso
/-- Useful: apply `congrFun` at `true`, then `congrArg` with `Prod.snd` and `String.length`.
`String.length_append : (s ++ t).length = s.length + t.length`. -/
theorem negate_not_iso : ¬ L2_1.IsIso negateK := by
  sorry
-- #endregion

/-! ### Functions that may have no answer -/

-- #region option
/-- Fill in the three laws. Useful: `cases h : f a <;> simp [optComp, h]`. -/
instance partialCategory : Category Partial where
  Hom  := fun (A B : Type) => A → Option B
  id   := fun (A : Type) (a : A) => some a
  comp g f := optComp g f
  id_comp f := by
    sorry
  comp_id f := by
    sorry
  assoc h g f := by
    sorry
-- #endregion

/-! ### Relations -/

-- #region rel
/-- `A → (B → Prop)`: an embellished function that returns a whole subset of `B`. -/
instance relCategory : Category Rel where
  Hom  := fun (A B : Type) => A → B → Prop
  id   := fun (A : Type) (a a' : A) => a = a'
  comp S R := fun a c => ∃ b, R a b ∧ S b c
  id_comp R := by
    sorry
  comp_id R := by
    sorry
  assoc T S R := by
    sorry
-- #endregion

/-! ### All at once -/

-- #region recipe
/-- Every recipe gives a category. Each law of the category is one law of the recipe. -/
instance kleisliCategory {M : Type → Type} (R : Recipe M) : Category (Kleisli R) where
  Hom  := fun (A B : Type) => A → M B
  id   := fun (A : Type) (a : A) => R.plain a
  comp g f := fun a => R.andThen (f a) g
  id_comp f := by
    sorry
  comp_id f := by
    sorry
  assoc h g f := by
    sorry
-- #endregion

end Cats.I.L3_2.Exercises
