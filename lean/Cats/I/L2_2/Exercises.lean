/-
Lecture 2.2: EXERCISES. Replace each `sorry` with a proof.

Open the `lean/` folder in VS Code (with the Lean 4 extension), or run `lake build` in it.
A finished proof makes the "declaration uses `sorry`" warning disappear.

Notation:  `A ⟶ B` arrow (\hom)   `g ⊚ f` g after f (\oo)   `𝟙 A` identity (\b1)

New in this file:
  `nomatch v`        finish, because `v` belongs to a type without values
  `fun x => ...`     a proof of `P → Q` is a function, so you may write it as one
  `constructor`      split `P ↔ Q` into its two directions
  `omega`            simple arithmetic with natural numbers and integers
-/
import Cats.I.L2_2.Defs
namespace Cats.I.L2_2.Exercises
open Cats Cats.I.L2_2
open Cats.I.L2_1 (Injective Surjective IsIso Epi Mono)

universe u v
variable {Obj : Type u} [Category.{u, v} Obj]

/-! ### The bridge: injective functions are exactly the monos of `Type` -/

-- #region inj_mono
theorem inj_mono {A B : Type} (f : A → B) (inj : Injective f) :
    Mono (Obj := Type) f := by
  sorry
-- #endregion

-- #region mono_inj
/-- Choose the test object and the two arrows. `point x : Unit → A` picks out `x`. -/
theorem mono_inj {A B : Type} (f : A → B)
    (mono : Mono (Obj := Type) f) : Injective f := by
  sorry
-- #endregion

/-! ### Monomorphisms, in any category: no elements available -/

-- #region id_mono
theorem id_mono (A : Obj) : Mono (𝟙 A) := by
  sorry
-- #endregion

-- #region mono_comp
theorem mono_comp {A B C : Obj} (f : A ⟶ B) (g : B ⟶ C)
    (hf : Mono f) (hg : Mono g) : Mono (g ⊚ f) := by
  sorry
-- #endregion

-- #region mono_of_comp
theorem mono_of_comp {A B C : Obj} (f : A ⟶ B) (g : B ⟶ C)
    (h : Mono (g ⊚ f)) : Mono f := by
  sorry
-- #endregion

-- #region split_mono
theorem split_mono {A B : Obj} (f : A ⟶ B) (r : B ⟶ A)
    (hr : r ⊚ f = 𝟙 A) : Mono f := by
  sorry
-- #endregion

-- #region balanced
theorem epi_split_mono_iso {A B : Obj} (f : A ⟶ B) (r : B ⟶ A)
    (hr : r ⊚ f = 𝟙 A) (hf : Epi f) : IsIso f := by
  sorry
-- #endregion

/-! ### Where the mirror cracks -/

-- #region retraction
/-- `a₀ : A` says that `A` is not empty. Useful: `if h : P then ... else ...`
gives you the proof `h` in the first branch, and `dite_eq_left` picks that branch. -/
theorem retraction {A B : Type} (f : A → B) (inj : Injective f) (a₀ : A) :
    ∃ r : B → A, ∀ x, r (f x) = x := by
  sorry
-- #endregion

/-! ### Empty, Unit -/

-- #region empty_unique
theorem empty_unique {A : Type} (g h : Empty → A) : g = h := by
  sorry
-- #endregion

-- #region to_empty_iso
theorem to_empty_iso {A : Type} (g : A → Empty) : IsIso (Obj := Type) g := by
  sorry
-- #endregion

-- #region points_separate
theorem points_separate {A B : Type} (f g : A → B)
    (h : ∀ p : Unit → A, f ∘ p = g ∘ p) : f = g := by
  sorry
-- #endregion

/-! ### Statements as types. Try to write each proof as a function, without tactics. -/

-- #region prop_lean
theorem imp_trans (P Q R : Prop) : (P → Q) → (Q → R) → (P → R) :=
  sorry

/-- A proof `h : P ∧ Q` is a pair. Its parts are `h.1` and `h.2`. -/
theorem and_left (P Q : Prop) : P ∧ Q → P :=
  sorry

/-- `¬ Q` is short for `Q → False`. -/
theorem contrapositive (P Q : Prop) : (P → Q) → (¬ Q → ¬ P) :=
  sorry

theorem not_not_intro (P : Prop) : P → ¬ ¬ P :=
  sorry
-- #endregion

-- #region even_iff
/-- Useful: `simp [evenBool]` unfolds the definition. -/
theorem even_iff (n : Nat) : evenBool n = true ↔ EvenProp n := by
  sorry
-- #endregion

end Cats.I.L2_2.Exercises
