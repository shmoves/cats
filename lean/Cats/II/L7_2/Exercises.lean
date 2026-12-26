/-
Lecture II 7.2: exercises. Replace every `sorry`. The solutions are in `Solutions.lean`.
-/
import Cats.II.L7_2.Defs
namespace Cats.II.L7_2.Exercises
open Cats Cats.II.L7_2
open Cats.I.L10_1 (constF)
open Cats.I.L10_2 (cross sums)

/-! ### Turning a monad round -/

-- #region constant
theorem no_value (R : Type) (w : ComonadOn (constF R)) (r : R) : False := by
  sorry

def constComonad (R : Type) (none : R → False) : ComonadOn (constF R) where
  extract   := { app := fun _ r => sorry, naturality := sorry }
  duplicate := { app := fun _ r => sorry, naturality := sorry }
  counit_left _  := sorry
  counit_right _ := sorry
  coassoc _      := sorry
-- #endregion

section
universe u v
variable {C : Type u} [Category.{u, v} C] {W : Functor C C}

-- #region one_counit
theorem one_counit (w w' : ComonadOn W) (same : ∀ A, del w A = del w' A) (A : C) :
    eps w A = eps w' A := by
  sorry
-- #endregion

-- #region extend_laws
theorem extend_eps (w : ComonadOn W) (A : C) : extend w (eps w A) = 𝟙 (W.obj A) := by
  sorry

theorem eps_extend (w : ComonadOn W) {A B : C} (f : W.obj A ⟶ B) : eps w B ⊚ extend w f = f := by
  sorry

theorem extend_extend (w : ComonadOn W) {A B X : C} (g : W.obj B ⟶ X) (f : W.obj A ⟶ B) :
    extend w (coAfter w g f) = extend w g ⊚ extend w f := by
  sorry
-- #endregion
end

-- #region down_comonad
def downComonad : ComonadOn down3 where
  extract   := { app := fun n => ⟨show 3 * (n.val / 3) ≤ n.val by sorry⟩,                 naturality := fun _ => rfl }
  duplicate := { app := fun n => ⟨show 3 * (n.val / 3) ≤ 3 * (3 * (n.val / 3) / 3) by sorry⟩, naturality := fun _ => rfl }
  counit_left _  := sorry
  counit_right _ := sorry
  coassoc _      := sorry
-- #endregion

/-! ### Comonoids -/

-- #region copy_then_apply
theorem copy_then_apply {M N : Type} (h : M → N) : cross h h ∘ (copy M).δ = (copy N).δ ∘ h := by
  sorry
-- #endregion

-- #region only_empty
theorem only_empty {M : Type} (m : ComonoidObj sums M) (x : M) : False := by
  sorry
-- #endregion

/-! ### Stores -/

-- #region rules
/-- By how much is this entry larger than the one before? Place 0 has no entry before it. -/
def rise (w : Store Nat Int) : Int := sorry

/-- The largest entry up to the position. -/
def record (w : Store Nat Int) : Int := sorry

def days : Nat → Int := fun n => [3, 5, 4, 8, 6].getD n 0

-- Remove the comment signs when you are done.
-- #guard (List.range 5).map (Store.extend rise (days, 0)).1 == [0, 2, -1, 4, -2]
-- #guard (List.range 5).map (Store.extend record (days, 0)).1 == [3, 5, 5, 8, 8]
-- #endregion

-- #region from_here
theorem fromHere_extract {A : Type} (w : Store Nat A) :
    streamComonad.extract.app A (fromHere w) = w.extract := by
  sorry

theorem fromHere_duplicate {A : Type} (w : Store Nat A) :
    streamComonad.duplicate.app A (fromHere w) = fromHere (Store.map fromHere w.duplicate) := by
  sorry
-- #endregion

-- #region life
/-- The rule of Life for one cell, on the 5 × 5 board. -/
def nextCell (w : Store Cell Bool) : Bool := sorry

/-- One step of the whole board. -/
def step (u : Cell → Bool) : Cell → Bool := sorry

-- Remove the comment signs when you are done.
-- #guard picture (step (three 2)) == [".....", "..#..", "..#..", "..#..", "....."]
-- #guard picture (step (step (three 2))) == picture (three 2)
-- #guard picture (step (three 0)) == ["..#..", "..#..", ".....", ".....", "....."]     -- at the wall
-- #guard picture (step (step (three 0))) == [".....", ".....", ".....", ".....", "....."]
-- #endregion

end Cats.II.L7_2.Exercises
