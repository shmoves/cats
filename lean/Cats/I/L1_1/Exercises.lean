/-
Lecture 1.1: EXERCISES. Replace each `sorry`.

Tactics that are enough for this file:
  `induction n with | zero => … | succ n ih => …`   prove it for 0, then step from n to n+1
  `induction xs with | nil => … | cons x xs ih => …`  the same for lists
  `calc a = b := p` then `_ = c := q`               chain equations
  `rw [h]`                                          rewrite with an equation
  `rfl`                                             both sides compute to the same thing
  `intro`, `exact`, `refine ⟨…, ?_⟩`                as usual
-/
import Cats.I.L1_1.Defs
namespace Cats.I.L1_1.Exercises
open Cats.I.L1_1

-- #region sum_acc
/-- Useful: `induction xs generalizing total` and `omega` for arithmetic. -/
theorem sumAcc_eq (xs : List Nat) (total : Nat) :
    sumAcc total xs = total + sum xs := by
  sorry

/-- The loop starts at 0, so it computes the declared sum. -/
theorem loop_correct (xs : List Nat) : sumAcc 0 xs = sum xs := by
  sorry
-- #endregion

-- #region counters_agree
/-- The laws alone determine what `read` returns. -/
theorem read_after (c : Counter) (h : c.Lawful) (n : Nat) :
    c.read (c.after n) = n := by
  sorry

/-- So no user can tell two lawful counters apart by ticking and reading. -/
theorem counters_agree (c d : Counter) (hc : c.Lawful) (hd : d.Lawful) (n : Nat) :
    c.read (c.after n) = d.read (d.after n) := by
  sorry
-- #endregion

-- #region no_barber
/-- `shaves b p` means "b shaves p". `↔` is "if and only if"; from `h : X ↔ Y`
you get `h.mp : X → Y` and `h.mpr : Y → X`. -/
theorem no_barber {Person : Type} (shaves : Person → Person → Prop) :
    ¬ ∃ b, ∀ p, shaves b p ↔ ¬ shaves p p := by
  sorry

/-- With "only" in place of "all and only", such a barber can exist, and even have a customer. -/
theorem only_barber : ∃ (Person : Type) (shaves : Person → Person → Prop) (b : Person),
    (∀ p, shaves b p → ¬ shaves p p) ∧ (∃ p, shaves b p) := by
  sorry
-- #endregion

-- #region swap
/-- `⟨b, a⟩` builds a pair, and `p.1`, `p.2` take it apart. Fill both with the same term. -/
def swapProgram {A B : Type} : A × B → B × A :=
  sorry

theorem swapProof {P Q : Prop} : P ∧ Q → Q ∧ P :=
  sorry
-- #endregion

-- #region curry
/-- Again one term for both. What does it do to its arguments? -/
def oneByOneProgram {A B C : Type} : (A × B → C) → (A → B → C) :=
  sorry

theorem oneByOneProof {P Q R : Prop} : (P ∧ Q → R) → (P → Q → R) :=
  sorry
-- #endregion

-- #region chop
/-- Solve the parts, combine the answers. `++` joins two lists. -/
theorem chop {A : Type} (op : A → A → A) (e : A)
    (assoc : ∀ a b c, op (op a b) c = op a (op b c))
    (left_id : ∀ a, op e a = a) (xs ys : List A) :
    combine op e (xs ++ ys) = op (combine op e xs) (combine op e ys) := by
  sorry
-- #endregion

end Cats.I.L1_1.Exercises
