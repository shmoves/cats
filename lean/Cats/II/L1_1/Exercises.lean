/-
Lecture II 1.1: EXERCISES. Replace each `sorry` with a proof.

New in this file:
  `h.1`, `h.2`                the two halves of an "and" `h`
  `h.mp`, `h.mpr`             the two directions of an "if and only if" `h`
  `Nat.le_antisymm h₁ h₂`     from `a ≤ b` and `b ≤ a` get `a = b`
  `Nat.le_trans h₁ h₂`        from `a ≤ b` and `b ≤ c` get `a ≤ c`
  `Nat.lt_of_not_le`, `Nat.le_of_not_lt`   turn "not ≤" into ">", and "not <" into "≥"
  `omega`                     proves facts about whole numbers with +, - and ≤, but no products
  `grind`                     proves, among other things, equations of school algebra
-/
import Cats.II.L1_1.Defs
namespace Cats.II.L1_1.Exercises
open Cats.II.L1_1

-- #region fact_unique
theorem fact_unique (f : Nat → Nat) (h0 : f 0 = 1)
    (hs : ∀ n, f (n + 1) = (n + 1) * f n) : f = fact := by
  sorry

/-- Without the first equation there are many solutions: any starting value will do. -/
theorem no_base (c : Nat) :
    ∃ f : Nat → Nat, f 0 = c ∧ ∀ n, f (n + 1) = (n + 1) * f n := by
  sorry
-- #endregion

-- #region root_unique
theorem root_unique (n r r' : Nat) (h : IsRoot n r) (h' : IsRoot n r') : r = r' := by
  sorry
-- #endregion

-- #region root_local
theorem root_local (n r : Nat) : IsRoot n r ↔ LocalRoot n r := by
  sorry
-- #endregion

-- #region root_mono
theorem root_mono (n m r t : Nat) (hr : IsRoot n r) (ht : IsRoot m t) (h : n ≤ m) : r ≤ t := by
  sorry
-- #endregion

-- #region live
theorem map_live {A B : Type} (f : A → B) (session : List A) (k : Nat) :
    (session.map f).take k = (session.take k).map f := by
  sorry

theorem reverse_not_live :
    ¬ ∀ (session : List Nat) (k : Nat), (session.reverse).take k = (session.take k).reverse := by
  sorry
-- #endregion

-- #region paths
theorem layers_are_paths (x₁ x₂ a₁ a₂ b₁ b₂ u v : Int) :
    layered x₁ x₂ a₁ a₂ b₁ b₂ u v = overPaths x₁ x₂ a₁ a₂ b₁ b₂ u v := by
  sorry
-- #endregion

-- #region one_moment
theorem one_moment (g a b c e : Int) (newton : c - b = b - a - g) :
    ((b + e) - a) * ((b + e) - a) + (c - (b + e)) * (c - (b + e)) - 2 * g * (b + e)
      = (b - a) * (b - a) + (c - b) * (c - b) - 2 * g * b + 2 * (e * e) := by
  sorry
-- #endregion

-- #region least_action
/-- If only the start is shared, one more term appears. It contains the last deviation. -/
theorem compare (g : Int) (h h' : Nat → Int) (start : h' 0 = h 0) (n : Nat)
    (newton : Newton g h (n + 1)) :
    action2 g h' (n + 1) = action2 g h (n + 1) + wobble (fun k => h' k - h k) (n + 1)
      + 2 * (h' (n + 1) - h (n + 1)) * (h (n + 1) - h n) := by
  sorry

theorem least_action (g : Int) (h h' : Nat → Int) (n : Nat) (newton : Newton g h (n + 1))
    (start : h' 0 = h 0) (finish : h' (n + 1) = h (n + 1)) :
    action2 g h (n + 1) ≤ action2 g h' (n + 1) := by
  sorry
-- #endregion

-- #region min_from_spec
theorem min_unique (a b m m' : Nat) (h : IsMin a b m) (h' : IsMin a b m') : m = m' := by
  sorry

theorem min_assoc (a b c ab bc l r : Nat) (hab : IsMin a b ab) (hbc : IsMin b c bc)
    (hl : IsMin ab c l) (hr : IsMin a bc r) : l = r := by
  sorry
-- #endregion

-- #region calls
theorem calls_eq (n : Nat) : calls n + 1 = 2 * fib (n + 1) := by
  sorry
-- #endregion

end Cats.II.L1_1.Exercises
