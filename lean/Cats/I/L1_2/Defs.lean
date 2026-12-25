/-
Lecture 1.2: What is a category? Small examples, and the definitions used by the exercises.
-/
import Cats.Category
namespace Cats.I.L1_2
open Cats

/-! ## A category given by a list of arrows and a table -/

-- #region chain
/-- Three objects. They are only names: there is nothing inside. -/
inductive Pt where
  | A | B | C

/-- Every arrow, with its two ends. An arrow here is only a name too, not a function. -/
inductive Arr : Pt → Pt → Type where
  | idA : Arr .A .A
  | idB : Arr .B .B
  | idC : Arr .C .C
  | f   : Arr .A .B
  | g   : Arr .B .C
  | h   : Arr .A .C

/-- The composition table: "second arrow, first arrow => composite". -/
def table : {X Y Z : Pt} → Arr Y Z → Arr X Y → Arr X Z
  | _, _, _, .idA, k    => k
  | _, _, _, .idB, k    => k
  | _, _, _, .idC, k    => k
  | _, _, _, .f,   .idA => .f
  | _, _, _, .g,   .idB => .g
  | _, _, _, .g,   .f   => .h      -- the only interesting entry
  | _, _, _, .h,   .idA => .h

instance chain : Category Pt where
  Hom  := Arr
  id   := fun | .A => .idA | .B => .idB | .C => .idC
  comp := table
  id_comp k := by cases k <;> rfl
  comp_id k := by cases k <;> rfl
  assoc m l k := by cases k <;> cases l <;> cases m <;> rfl
-- #endregion

-- #region composable
/-- Composing is only possible when the ends meet: `f` ends at `B`, and `g` starts there. -/
example {Obj : Type} [Category Obj] {A B C : Obj} (f : A ⟶ B) (g : B ⟶ C) : A ⟶ C :=
  g ⊚ f
-- #endregion

/-! ## Sizes -/

-- #region sizes
/-- The collection of all small types is not itself a small type. It lives one level up. -/
example : Type 1 := Type
example : Type 2 := Type 1
-- #endregion

/-! ## Functions between types satisfy the laws -/

-- #region function-laws
theorem comp_assoc {A B C D : Type} (h : C → D) (g : B → C) (f : A → B) :
    (h ∘ g) ∘ f = h ∘ (g ∘ f) := by
  funext x                                  -- compare the two functions at one input x
  calc ((h ∘ g) ∘ f) x = (h ∘ g) (f x) := rfl
    _                  = h (g (f x))   := rfl
    _                  = h ((g ∘ f) x) := rfl
    _                  = (h ∘ (g ∘ f)) x := rfl
-- #endregion

/-! ## Things that fail -/

-- #region floats
-- `#guard` evaluates a test while the file is compiled, and complains if the answer is not `true`.
#guard (0.1 + 0.2) + 0.3 != 0.1 + (0.2 + 0.3)
#guard (0.1 * 0.2) * 0.3 != 0.1 * (0.2 * 0.3)
-- #endregion

-- #region bottom
/-- This never returns. The word `partial` switches off Lean's check that it does. -/
partial def spin (n : Nat) : Nat := spin (n + 1)

/-- The honest version of "there may be no answer": the type says so. -/
def predecessor : Nat → Option Nat
  | 0     => none
  | n + 1 => some n
-- #endregion

/-! ## Used by the exercises -/

-- #region one
/-- A type with exactly one value, to serve as the only object of a category. -/
inductive One where
  | star
-- #endregion

end Cats.I.L1_2
