/-
Lecture 5.2: EXERCISES. Replace each `sorry` with a definition or a proof.

Notation:  `A ≅ B` isomorphism (\iso or \cong)   `A × B` product (\x)   `A ⊕ B` sum (\oplus)
Lean writes `Unit` for the type 1 (its value is `()`) and `Empty` for the type 0.

An isomorphism is a record with four fields. A good way to start is

  where
    to      := sorry
    back    := sorry
    back_to := sorry
    to_back := sorry

Then fill in `to` and `back`, and only then the two round trips.

What is enough for this file:
  `| .inl a => … | .inr b => …`   split into cases
  `fun (a, b) => …`               take a pair apart
  `nomatch v`                     finish when `v : Empty`: there is no case to write
  `rfl`                           both sides compute to the same thing
-/
import Cats.I.L5_2.Defs
namespace Cats.I.L5_2.Exercises
open Cats.I.L5_2

variable {A B C : Type}

/-! ### The laws -/

-- #region assoc
def prodAssoc : A × (B × C) ≅ (A × B) × C :=
  sorry

def sumAssoc : A ⊕ (B ⊕ C) ≅ (A ⊕ B) ⊕ C :=
  sorry
-- #endregion

-- #region zero
def sumEmpty : A ⊕ Empty ≅ A :=
  sorry

def prodEmpty : A × Empty ≅ Empty :=
  sorry
-- #endregion

-- #region distrib
def distrib : A × (B ⊕ C) ≅ (A × B) ⊕ (A × C) :=
  sorry
-- #endregion

/-! ### No subtraction -/

-- #region no_negatives
def noNegatives (e : A ⊕ B ≅ Empty) : A ≅ Empty :=
  sorry
-- #endregion

-- #region hotel
def hotel : Unit ⊕ Nat ≅ Nat :=
  sorry
-- #endregion

/-! ### Types and statements -/

-- #region inhabited
/-- `Nonempty A` is the statement "A has at least one element". A proof of it is `⟨a⟩`. -/
theorem nonempty_sum : Nonempty (A ⊕ B) ↔ Nonempty A ∨ Nonempty B := by
  sorry
-- #endregion

/-! ### Type equations -/

-- #region list_eq
def listEq : MyList A ≅ Unit ⊕ (A × MyList A) :=
  sorry
-- #endregion

-- #region series
/-- `(n : Nat) × Pow A n` is the infinite sum. Its elements are pairs `⟨n, p⟩` with `p : Pow A n`. -/
def toSeries : MyList A → (n : Nat) × Pow A n :=
  sorry

def ofPow : (n : Nat) → Pow A n → MyList A :=
  sorry

theorem ofPow_toSeries : ∀ l : MyList A, ofPow (toSeries l).1 (toSeries l).2 = l :=
  sorry

theorem toSeries_ofPow : ∀ (n : Nat) (p : Pow A n), toSeries (ofPow n p) = ⟨n, p⟩ :=
  sorry
-- #endregion

-- #region streams
/-- Finite lists and infinite sequences together. -/
def Colist (A : Type) : Type := MyList A ⊕ (Nat → A)

/-- Put `a` in front of the infinite sequence `s`. -/
def push (a : A) (s : Nat → A) : Nat → A
  | 0     => a
  | n + 1 => s n

def colistEq : Colist A ≅ Unit ⊕ (A × Colist A) :=
  sorry
-- #endregion

-- #region no_base
/-- The type equation `X = A × X`, handed to Lean as it stands. -/
inductive NoBase (A : Type) where
  | mk (head : A) (tail : NoBase A)

/-- Useful: a function out of `NoBase A` may call itself on the tail. -/
def NoBase.absurd : NoBase A → Empty :=
  sorry

def noBase : NoBase A ≅ Empty :=
  sorry
-- #endregion

end Cats.I.L5_2.Exercises
