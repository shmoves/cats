/-
Lecture II 7.2: SOLUTIONS. Spoilers! Work in `Exercises.lean` first.
-/
import Cats.II.L7_2.Defs
namespace Cats.II.L7_2.Solutions
open Cats Cats.II.L7_2
open Cats.I.L10_1 (constF)
open Cats.I.L10_2 (cross sums)

/-! ### Turning a monad round -/

-- #region constant
/-- The constant functor `R` is a comonad at most when `R` has no values: look at `ε` at the empty type. -/
theorem no_value (R : Type) (w : ComonadOn (constF R)) (r : R) : False :=
  (show Empty from w.extract.app Empty r).elim

/-- And if `R` has no values, it is one. There is nothing to check. -/
def constComonad (R : Type) (none : R → False) : ComonadOn (constF R) where
  extract   := { app := fun _ r => (none r).elim, naturality := fun _ => funext fun r => (none r).elim }
  duplicate := { app := fun _ r => r,             naturality := fun _ => rfl }
  counit_left _  := funext fun r => (none r).elim
  counit_right _ := rfl
  coassoc _      := rfl
-- #endregion

section
universe u v
variable {C : Type u} [Category.{u, v} C] {W : Functor C C}

-- #region one_counit
/-- Two comonads on one functor with the same `δ` have the same `ε`. -/
theorem one_counit (w w' : ComonadOn W) (same : ∀ A, del w A = del w' A) (A : C) :
    eps w A = eps w' A := by
  calc eps w A
    _ = eps w A ⊚ (W.map (eps w' A) ⊚ del w' A) := by rw [map_eps_del, Category.comp_id]
    _ = (eps w A ⊚ W.map (eps w' A)) ⊚ del w' A := (Category.assoc _ _ _).symm
    _ = (eps w' A ⊚ eps w (W.obj A)) ⊚ del w' A := by rw [eps_nat]
    _ = eps w' A ⊚ (eps w (W.obj A) ⊚ del w A)  := by rw [Category.assoc, same]
    _ = eps w' A                                := by rw [eps_del, Category.comp_id]
-- #endregion

-- #region extend_laws
theorem extend_eps (w : ComonadOn W) (A : C) : extend w (eps w A) = 𝟙 (W.obj A) :=
  map_eps_del w A

theorem eps_extend (w : ComonadOn W) {A B : C} (f : W.obj A ⟶ B) : eps w B ⊚ extend w f = f := by
  calc eps w B ⊚ (W.map f ⊚ del w A)
    _ = (eps w B ⊚ W.map f) ⊚ del w A        := (Category.assoc _ _ _).symm
    _ = (f ⊚ eps w (W.obj A)) ⊚ del w A      := by rw [eps_nat]
    _ = f ⊚ (eps w (W.obj A) ⊚ del w A)      := Category.assoc _ _ _
    _ = f                                    := by rw [eps_del, Category.comp_id]

theorem extend_extend (w : ComonadOn W) {A B X : C} (g : W.obj B ⟶ X) (f : W.obj A ⟶ B) :
    extend w (coAfter w g f) = extend w g ⊚ extend w f := by
  calc W.map (g ⊚ (W.map f ⊚ del w A)) ⊚ del w A
    _ = W.map g ⊚ (W.map (W.map f) ⊚ (W.map (del w A) ⊚ del w A)) := by
          rw [W.map_comp, W.map_comp, Category.assoc, Category.assoc]
    _ = W.map g ⊚ (W.map (W.map f) ⊚ (del w (W.obj A) ⊚ del w A)) := by rw [del_del]
    _ = W.map g ⊚ ((W.map (W.map f) ⊚ del w (W.obj A)) ⊚ del w A) := by rw [Category.assoc (W.map (W.map f))]
    _ = W.map g ⊚ ((del w B ⊚ W.map f) ⊚ del w A)                 := by rw [del_nat]
    _ = (W.map g ⊚ del w B) ⊚ (W.map f ⊚ del w A)                 := by
          rw [Category.assoc (del w B), Category.assoc (W.map g)]
-- #endregion
end

-- #region down_comonad
/-- Rounding down is a comonad: all three laws compare arrows of an order. -/
def downComonad : ComonadOn down3 where
  extract   := { app := fun n => ⟨show 3 * (n.val / 3) ≤ n.val by omega⟩,                 naturality := fun _ => rfl }
  duplicate := { app := fun n => ⟨show 3 * (n.val / 3) ≤ 3 * (3 * (n.val / 3) / 3) by omega⟩, naturality := fun _ => rfl }
  counit_left _  := rfl
  counit_right _ := rfl
  coassoc _      := rfl
-- #endregion

/-! ### Comonoids -/

-- #region copy_then_apply
/-- Copy and apply twice, or apply once and copy. -/
theorem copy_then_apply {M N : Type} (h : M → N) : cross h h ∘ (copy M).δ = (copy N).δ ∘ h := rfl
-- #endregion

-- #region only_empty
/-- With tagged sums as tensor, only empty types are comonoids. -/
theorem only_empty {M : Type} (m : ComonoidObj sums M) (x : M) : False :=
  (show Empty from m.ε x).elim
-- #endregion

/-! ### Stores -/

-- #region rules
/-- By how much is this entry larger than the one before? Place 0 has no entry before it. -/
def rise (w : Store Nat Int) : Int :=
  if pos w = 0 then 0 else w.extract - peek (pos w - 1) w

/-- The largest entry up to the position. -/
def record (w : Store Nat Int) : Int :=
  (List.range (pos w + 1)).foldl (fun m t => max m (peek t w)) (peek 0 w)

def days : Nat → Int := fun n => [3, 5, 4, 8, 6].getD n 0

#guard (List.range 5).map (Store.extend rise (days, 0)).1 == [0, 2, -1, 4, -2]
#guard (List.range 5).map (Store.extend record (days, 0)).1 == [3, 5, 5, 8, 8]
-- #endregion

-- #region from_here
/-- Look and then forget the past, or forget the past and then look. -/
theorem fromHere_extract {A : Type} (w : Store Nat A) :
    streamComonad.extract.app A (fromHere w) = w.extract := rfl

theorem fromHere_duplicate {A : Type} (w : Store Nat A) :
    streamComonad.duplicate.app A (fromHere w) = fromHere (Store.map fromHere w.duplicate) := by
  obtain ⟨u, s⟩ := w
  funext n m
  show u (s + (n + m)) = u (s + n + m)
  rw [Nat.add_assoc]
-- #endregion

-- #region life
/-- The rule of Life for one cell, on the 5 × 5 board. -/
def nextCell (w : Store Cell Bool) : Bool :=
  let alive := (touching (pos w)).countP fun c => peek c w
  alive == 3 || (w.extract && alive == 2)

/-- One step of the whole board. -/
def step (u : Cell → Bool) : Cell → Bool := (Store.extend nextCell (u, (0, 0))).1

#guard picture (step (three 2)) == [".....", "..#..", "..#..", "..#..", "....."]
#guard picture (step (step (three 2))) == picture (three 2)
#guard picture (step (three 0)) == ["..#..", "..#..", ".....", ".....", "....."]     -- at the wall
#guard picture (step (step (three 0))) == [".....", ".....", ".....", ".....", "....."]
-- #endregion

end Cats.II.L7_2.Solutions
