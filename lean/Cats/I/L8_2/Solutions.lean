/-
Lecture 8.2: SOLUTIONS. Spoilers! Work in `Exercises.lean` first.
-/
import Cats.I.L8_2.Defs
namespace Cats.I.L8_2.Solutions
open Cats Cats.I.L8_2

variable {A B C : Type}

-- #region exp_option
def expOption : (Option B → A) ≅ A × (B → A) where
  to   h := (h none, fun b => h (some b))
  back := fun (a, f) => fun
    | none   => a
    | some b => f b
  back_to h := by
    funext x
    cases x with
    | none   => rfl
    | some b => rfl
  to_back := fun (_, _) => rfl
-- #endregion

-- #region distrib
def distribute : A × (B ⊕ C) → (A × B) ⊕ (A × C) :=
  fun (a, x) => later x a
where
  /-- Two functions, one per tag. Each waits for an `a`. -/
  later : B ⊕ C → (A → (A × B) ⊕ (A × C)) :=
    cases (fun b => fun a => .inl (a, b), fun c => fun a => .inr (a, c))
-- #endregion

-- #region tautologies
theorem or_swap (P Q : Prop) : P ∨ Q → Q ∨ P
  | .inl p => .inr p
  | .inr q => .inl q

theorem use_twice (P Q : Prop) : (P → P → Q) → (P → Q) :=
  fun f p => f p p

theorem and_over_or (P Q R : Prop) : P ∧ (Q ∨ R) → (P ∧ Q) ∨ (P ∧ R)
  | ⟨p, .inl q⟩ => .inl ⟨p, q⟩
  | ⟨p, .inr r⟩ => .inr ⟨p, r⟩

theorem imp_of_or (P Q : Prop) : ¬ P ∨ Q → (P → Q)
  | .inl np => fun p => nomatch np p
  | .inr q  => fun _ => q
-- #endregion

-- #region de_morgan
theorem not_or_iff (P Q : Prop) : ¬ (P ∨ Q) ↔ ¬ P ∧ ¬ Q :=
  case_law False P Q          -- the first law of exponents, with base False

theorem not_and_of (P Q : Prop) : ¬ P ∨ ¬ Q → ¬ (P ∧ Q)
  | .inl np => fun h => np h.1
  | .inr nq => fun h => nq h.2

theorem not_and_dec (P Q : Prop) (d : P ∨ ¬ P) : ¬ (P ∧ Q) → ¬ P ∨ ¬ Q :=
  fun h => match d with
    | .inl p  => .inr (fun q => h ⟨p, q⟩)
    | .inr np => .inl np
-- #endregion

-- #region triple
theorem triple_not (P : Prop) : ¬ ¬ ¬ P → ¬ P :=
  fun nnn => fun p => nnn (fun np => np p)
-- #endregion

-- #region not_not_em
theorem not_not_em (P : Prop) : ¬ ¬ (P ∨ ¬ P) :=
  fun k => k (.inr (fun p => k (.inl p)))
-- #endregion

-- #region em_iff
theorem dne_of_em : (∀ P : Prop, P ∨ ¬ P) → (∀ P : Prop, ¬ ¬ P → P) :=
  fun em P nn => match em P with
    | .inl p  => p
    | .inr np => nomatch nn np

theorem em_of_dne : (∀ P : Prop, ¬ ¬ P → P) → (∀ P : Prop, P ∨ ¬ P) :=
  fun dne P => dne (P ∨ ¬ P) (not_not_em P)
-- #endregion

-- #region dec_and
/-- A decision: either a value of `A`, or a refutation. -/
abbrev Dec (A : Type) : Type := A ⊕ (A → Empty)

def decProd : Dec A → Dec B → Dec (A × B)
  | .inl a,  .inl b  => .inl (a, b)
  | .inr na, _       => .inr (fun (a, _) => na a)
  | _,       .inr nb => .inr (fun (_, b) => nb b)

def decFun : Dec A → Dec B → Dec (A → B)
  | _,       .inl b  => .inl (fun _ => b)
  | .inr na, _       => .inl (fun a => nomatch na a)
  | .inl a,  .inr nb => .inr (fun f => nb (f a))
-- #endregion

end Cats.I.L8_2.Solutions
