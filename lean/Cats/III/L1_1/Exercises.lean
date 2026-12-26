/-
Lecture III 1.1: exercises. Replace every `sorry`.
-/
import Cats.III.L1_1.Defs
namespace Cats.III.L1_1.Exercises
open Cats Cats.III.L1_1 Cats.III.L1_1.Term
open Cats.II.L3_2 (Mon lists natAdd)
open Cats.II.L8_1 (MonF monF)

/-! ## A language that cannot interpret itself -/

-- #region interpreter
/-- Whatever `interpret` does: some function `Nat → Nat` is the meaning of no program number. -/
theorem no_interpreter (interpret : Nat → (Nat → Nat)) :
    ¬ ∀ g : Nat → Nat, ∃ code, interpret code = g := by
  sorry
-- #endregion

/-! ## Two squares side by side -/

-- #region pasting
theorem paste {C : Type} [Category C] {A B D A' B' D' : C}
    (f : A ⟶ B) (g : B ⟶ D) (f' : A' ⟶ B') (g' : B' ⟶ D')
    (a : A ⟶ A') (b : B ⟶ B') (d : D ⟶ D')
    (left : b ⊚ f = f' ⊚ a) (right : d ⊚ g = g' ⊚ b) :
    d ⊚ (g ⊚ f) = (g' ⊚ f') ⊚ a := by
  sorry
-- #endregion

/-! ## Counting variables -/

-- #region counts
/-- How often does the variable `v` occur in the expression? -/
def count (v : Bool) : Term Bool → Nat
  | var w   => if w = v then 1 else 0
  | unit    => 0
  | mul l r => count v l + count v r

theorem count_subst (v : Bool) (t : Term Bool) (σ : Bool → Term Bool) :
    count v (subst t σ) = count true t * count v (σ true) + count false t * count v (σ false) := by
  sorry
-- #endregion

/-! ## From trees to lists -/

-- #region letters-subst
theorem letters_subst {X Y : Type} (t : Term X) (σ : X → Term Y) :
    letters (subst t σ) = (letters t).flatMap (fun x => letters (σ x)) := by
  sorry
-- #endregion

/-! ## The algebra hidden in an evaluator -/

-- #region hidden
/-- `h` evaluates whole expressions, and obeys the two laws. Then it is `run` of some algebra. -/
theorem hidden {A : Type} (h : Term A → A)
    (one : ∀ a, h (var a) = a)
    (two : ∀ tt, h (flattenTerm tt) = h (mapTerm h tt)) :
    ∃ act : MonF A → A, h = run ⟨A, act⟩ := by
  sorry
-- #endregion

/-! ## A prover for monoids -/

-- #region prover
/-- Prove this without using a single law of `M` by hand. -/
theorem long_law (M : Mon) (a b c : M.Carrier) :
    M.mul (M.mul a (M.mul M.one b)) (M.mul c (M.mul M.one a))
      = M.mul a (M.mul (M.mul b c) (M.mul a M.one)) := by
  sorry
-- #endregion

end Cats.III.L1_1.Exercises
