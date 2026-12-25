/-
Lecture 8.2: EXERCISES. Replace each `sorry` with a program or a proof.

What is enough for this file:
  `fun x => …`                    a function, or a proof of an implication
  `⟨a, b⟩`                        a pair, or a proof of an "and"
  `.inl a`, `.inr b`              the two ways into a sum, or into an "or"
  `| .inl a => … | .inr b => …`   split into cases
  `h.1`, `h.2`                    the two parts of a pair
  `nomatch v`                     finish when `v : Empty` or `v : False`
  `funext x`, `cases x`, `rfl`    for round trips that compare functions
`¬ P` is an abbreviation for `P → False`.
-/
import Cats.I.L8_2.Defs
namespace Cats.I.L8_2.Exercises
open Cats Cats.I.L8_2

variable {A B C : Type}

/-! ### Laws of exponents -/

-- #region exp_option
def expOption : (Option B → A) ≅ A × (B → A) :=
  sorry
-- #endregion

-- #region distrib
/-- The interesting direction of the distributive law. Do not split the sum directly:
first build a function out of `B ⊕ C` whose result is again a function. -/
def distribute : A × (B ⊕ C) → (A × B) ⊕ (A × C) :=
  sorry
-- #endregion

/-! ### The dictionary -/

-- #region tautologies
theorem or_swap (P Q : Prop) : P ∨ Q → Q ∨ P :=
  sorry

theorem use_twice (P Q : Prop) : (P → P → Q) → (P → Q) :=
  sorry

theorem and_over_or (P Q R : Prop) : P ∧ (Q ∨ R) → (P ∧ Q) ∨ (P ∧ R) :=
  sorry

theorem imp_of_or (P Q : Prop) : ¬ P ∨ Q → (P → Q) :=
  sorry
-- #endregion

/-! ### Classical or not -/

-- #region de_morgan
theorem not_or_iff (P Q : Prop) : ¬ (P ∨ Q) ↔ ¬ P ∧ ¬ Q :=
  sorry

theorem not_and_of (P Q : Prop) : ¬ P ∨ ¬ Q → ¬ (P ∧ Q) :=
  sorry

/-- With a decision for `P`, the last direction works too. -/
theorem not_and_dec (P Q : Prop) (d : P ∨ ¬ P) : ¬ (P ∧ Q) → ¬ P ∨ ¬ Q :=
  sorry
-- #endregion

-- #region triple
theorem triple_not (P : Prop) : ¬ ¬ ¬ P → ¬ P :=
  sorry
-- #endregion

-- #region not_not_em
theorem not_not_em (P : Prop) : ¬ ¬ (P ∨ ¬ P) :=
  sorry
-- #endregion

-- #region em_iff
theorem dne_of_em : (∀ P : Prop, P ∨ ¬ P) → (∀ P : Prop, ¬ ¬ P → P) :=
  sorry

theorem em_of_dne : (∀ P : Prop, ¬ ¬ P → P) → (∀ P : Prop, P ∨ ¬ P) :=
  sorry
-- #endregion

/-! ### Decisions as data -/

-- #region dec_and
/-- A decision: either a value of `A`, or a refutation. -/
abbrev Dec (A : Type) : Type := A ⊕ (A → Empty)

def decProd : Dec A → Dec B → Dec (A × B) :=
  sorry

def decFun : Dec A → Dec B → Dec (A → B) :=
  sorry
-- #endregion

end Cats.I.L8_2.Exercises
