/-
Lecture 2.1: EXERCISES. Replace each `sorry` with a proof.

Open the `lean/` folder in VS Code (with the Lean 4 extension), or run `lake build` in it.
A finished proof makes the "declaration uses `sorry`" warning disappear.

Notation:  `A ⟶ B` arrow (\hom)   `g ⊚ f` g after f (\oo)   `𝟙 A` identity (\b1)

Tactics that are enough for this file:
  `intro x`                    assume, or take an arbitrary x
  `obtain ⟨x, hx⟩ := h`        open an "exists" or an "and"
  `refine ⟨w, ?_, ?_⟩`         give a witness, leave the rest as goals
  `rw [h]`, `rw [← h]`         rewrite with an equation, forwards or backwards
  `calc a = b := p; _ = c := q`  chain equations
  `apply h`, `exact h`         use a fact
-/
import Cats.I.L2_1.Defs
namespace Cats.I.L2_1.Exercises
open Cats Cats.I.L2_1

universe u v
variable {Obj : Type u} [Category.{u, v} Obj]

/-! ### Isomorphisms, in any category -/

-- #region inverse_unique
/-- A left inverse and a right inverse of the same arrow are equal.
Useful: `Category.comp_id`, `Category.id_comp`, `Category.assoc`. -/
theorem inverse_unique {A B : Obj} (f : A ⟶ B) (g h : B ⟶ A)
    (hg : g ⊚ f = 𝟙 A) (hh : f ⊚ h = 𝟙 B) : g = h := by
  sorry
-- #endregion

-- #region iso_comp
theorem iso_comp {A B C : Obj} (f : A ⟶ B) (g : B ⟶ C)
    (hf : IsIso f) (hg : IsIso g) : IsIso (g ⊚ f) := by
  sorry
-- #endregion

/-! ### Functions between types: elements allowed -/

-- #region bijective_iso
/-- `IsIso (Obj := Type) f` is `IsIso f` in the category of types. Lean needs the reminder,
because `f : A → B` is a plain function and does not say which category is meant.
Useful: `Classical.choose (surj y)` is some preimage of `y`,
and `Classical.choose_spec (surj y)` proves that it is one. -/
theorem bijective_iso {A B : Type} (f : A → B)
    (inj : Injective f) (surj : Surjective f) : IsIso (Obj := Type) f := by
  sorry
-- #endregion

-- #region image_factor
/-- The image of `f`: elements of `B` bundled with a proof that something hits them. -/
def Image {A B : Type} (f : A → B) : Type := { y : B // ∃ x, f x = y }

def abstraction {A B : Type} (f : A → B) : A → Image f := fun x => ⟨f x, x, rfl⟩
def modelling   {A B : Type} (f : A → B) : Image f → B := fun y => y.val

/-- Useful: `Subtype.ext` proves two bundled elements equal from equality of their values. -/
theorem image_factor {A B : Type} (f : A → B) :
    Surjective (abstraction f) ∧ Injective (modelling f)
      ∧ modelling f ∘ abstraction f = f := by
  sorry
-- #endregion

-- #region cantor
/-- Useful: from `h : p = q` between functions, `congrFun h n : p n = q n`. -/
theorem cantor (e : Nat → (Nat → Bool)) : ¬ Surjective e := by
  sorry
-- #endregion

/-! ### The bridge: surjective functions are exactly the epis of `Type` -/

-- #region surj_epi
/-- Useful: `funext y` reduces an equation between functions to one at a point `y`.
Then rewrite the goal (not a hypothesis) so that `f x` appears. -/
theorem surj_epi {A B : Type} (f : A → B) (surj : Surjective f) :
    Epi (Obj := Type) f := by
  sorry
-- #endregion

-- #region epi_surj
/-- Choose the test object `C` and the two arrows cleverly. `C := Prop` works.
Useful: `propext` turns `p ↔ q` into `p = q`. -/
theorem epi_surj {A B : Type} (f : A → B)
    (epi : Epi (Obj := Type) f) : Surjective f := by
  sorry
-- #endregion

/-! ### Epimorphisms, in any category: no elements available -/

-- #region epi_comp
theorem epi_comp {A B C : Obj} (f : A ⟶ B) (g : B ⟶ C)
    (hf : Epi f) (hg : Epi g) : Epi (g ⊚ f) := by
  sorry
-- #endregion

-- #region epi_of_comp
theorem epi_of_comp {A B C : Obj} (f : A ⟶ B) (g : B ⟶ C)
    (h : Epi (g ⊚ f)) : Epi g := by
  sorry
-- #endregion

-- #region split_epi
theorem split_epi {A B : Obj} (f : A ⟶ B) (s : B ⟶ A)
    (hs : f ⊚ s = 𝟙 B) : Epi f := by
  sorry

theorem iso_epi {A B : Obj} (f : A ⟶ B) (hf : IsIso f) : Epi f := by
  sorry
-- #endregion

/-! ### An epi that is not surjective in any sense -/

-- #region up_epi
theorem up_epi : Epi up := by
  sorry

theorem up_not_iso : ¬ IsIso up := by
  sorry
-- #endregion

end Cats.I.L2_1.Exercises
