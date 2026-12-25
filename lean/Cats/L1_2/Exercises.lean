/-
Lecture 1.2: EXERCISES. Replace each `sorry` with a proof (or, where the text says so, with data).

Open the `lean/` folder in an editor with Lean 4 support, or run `lake build` in it.
A finished exercise makes the "declaration uses `sorry`" warning disappear.

Notation:  `A ⟶ B` arrow (\hom)   `g ⊚ f` g after f (\oo)   `𝟙 A` identity (\b1)

The laws of a category, as you can use them here:
  `Category.id_comp f`   : 𝟙 B ⊚ f = f
  `Category.comp_id f`   : f ⊚ 𝟙 A = f
  `Category.assoc h g f` : (h ⊚ g) ⊚ f = h ⊚ (g ⊚ f)
Add `.symm` to read an equation from right to left.
-/
import Cats.L1_2.Defs
namespace Cats.L1_2.Exercises
open Cats Cats.L1_2

universe u v
variable {Obj : Type u} [Category.{u, v} Obj]

/-! ### Russell and the barber: one argument -/

-- #region no_barber
/-- Read `shaves b x` as "b shaves x". Nobody shaves exactly those who do not shave themselves.
Read `rel b x` as "x is an element of b" instead, and this is Russell's paradox. -/
theorem no_barber {X : Type} (rel : X → X → Prop) :
    ¬ ∃ b, ∀ x, rel b x ↔ ¬ rel x x := by
  sorry
-- #endregion

/-! ### Identities, in any category -/

-- #region id_unique
/-- An arrow `e` that behaves like an identity on the left is the identity. -/
theorem id_unique {A : Obj} (e : A ⟶ A)
    (he : ∀ {X : Obj} (f : X ⟶ A), e ⊚ f = f) : e = 𝟙 A := by
  sorry
-- #endregion

-- #region sub_identity
/-- For subtraction, `0` is an identity on the right... -/
theorem sub_right_identity : ∀ x : Int, x - 0 = x := by
  sorry

/-- ...but nothing is an identity on the left. -/
theorem sub_no_left_identity : ¬ ∃ e : Int, ∀ x : Int, e - x = x := by
  sorry
-- #endregion

/-! ### Associativity, in any category -/

-- #region four
/-- Moving all brackets of a chain of four arrows. Useful: `Category.assoc`. -/
theorem four {A B C D E : Obj} (f : A ⟶ B) (g : B ⟶ C) (h : C ⟶ D) (k : D ⟶ E) :
    ((k ⊚ h) ⊚ g) ⊚ f = k ⊚ (h ⊚ (g ⊚ f)) := by
  sorry
-- #endregion

-- #region reassoc
/-- `(A × B) × C` and `A × (B × C)` are different types. Write the translations. -/
def right {A B C : Type} : (A × B) × C → A × (B × C) := sorry
def left  {A B C : Type} : A × (B × C) → (A × B) × C := sorry

theorem left_right {A B C : Type} (p : (A × B) × C) : left (right p) = p := by
  sorry
theorem right_left {A B C : Type} (q : A × (B × C)) : right (left q) = q := by
  sorry
-- #endregion

/-! ### Building a category -/

-- #region additive
/-- One object; the arrows are the natural numbers; composing means adding.
Fill in the data first, then the three laws. -/
instance additive : Category One where
  Hom _ _  := Nat
  id _     := sorry
  comp m n := sorry
  id_comp  := sorry
  comp_id  := sorry
  assoc    := sorry
-- #endregion

/-! ### Functions from a type to itself -/

-- #region not_not_id
/-- `not` maps `Bool` to `Bool`, but it is not the identity... -/
theorem not_ne_id : (fun b : Bool => !b) ≠ (fun b => b) := by
  sorry

/-- ...although doing it twice is. -/
theorem not_comp_not : (fun b : Bool => !b) ∘ (fun b => !b) = (fun b => b) := by
  sorry
-- #endregion

/-! ### Groupoids: one equation for everyone gives both -/

-- #region one_sided
/-- If *every* arrow can be undone in the sense `g ⊚ f = 𝟙 A`,
then the other equation, `f ⊚ g = 𝟙 B`, comes for free. -/
theorem one_sided (undo : ∀ {A B : Obj} (f : A ⟶ B), ∃ g : B ⟶ A, g ⊚ f = 𝟙 A)
    {A B : Obj} (f : A ⟶ B) : ∃ g : B ⟶ A, g ⊚ f = 𝟙 A ∧ f ⊚ g = 𝟙 B := by
  sorry
-- #endregion

end Cats.L1_2.Exercises
