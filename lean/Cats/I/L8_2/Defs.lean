/-
Lecture 8.2: Type algebra, Curry-Howard-Lambek. Definitions used by the exercises.
-/
import Cats.Category
namespace Cats.I.L8_2
open Cats

-- #region iso
/-- As in Lecture 5.2: two programs, and a proof for each round trip. -/
structure Iso (A B : Type) where
  to      : A → B
  back    : B → A
  back_to : ∀ a, back (to a) = a
  to_back : ∀ b, to (back b) = b

/-- `A ≅ B` is the type of isomorphisms from `A` to `B`. -/
scoped infix:15 " ≅ " => Iso
-- #endregion

variable {A B C D : Type}

def Iso.refl (A : Type) : A ≅ A where
  to a      := a
  back a    := a
  back_to _ := rfl
  to_back _ := rfl

def Iso.symm (e : A ≅ B) : B ≅ A where
  to      := e.back
  back    := e.to
  back_to := e.to_back
  to_back := e.back_to

def Iso.trans (e : A ≅ B) (f : B ≅ C) : A ≅ C where
  to a      := f.to (e.to a)
  back c    := e.back (f.back c)
  back_to a := by rw [f.back_to, e.back_to]
  to_back c := by rw [e.to_back, f.to_back]

/-! ## The laws of exponents -/

-- #region split
/-- From one function on a sum to two functions: ask it about each kind of input. -/
def split : (B ⊕ C → A) → (B → A) × (C → A) :=
  fun h => (fun b => h (.inl b), fun c => h (.inr c))

/-- From two functions to one: look at the tag, then use the function for that tag. -/
def cases : (B → A) × (C → A) → (B ⊕ C → A) :=
  fun (f, g) => fun
    | .inl b => f b
    | .inr c => g c
-- #endregion

-- #region exp-sum
def expSum : (B ⊕ C → A) ≅ (B → A) × (C → A) where
  to   := split
  back := cases
  back_to h := by
    funext x                 -- two functions are equal if they agree at every x
    cases x with             -- x has one of two tags
    | inl b => rfl
    | inr c => rfl
  to_back := fun (_, _) => rfl
-- #endregion

-- #region exp-prod
def expProd : (C → (B → A)) ≅ (B × C → A) where
  to   f := fun (b, c) => f c b
  back g := fun c => fun b => g (b, c)
  back_to _ := rfl
  to_back _ := rfl
-- #endregion

-- #region prod-exp
def prodExp : (C → A × B) ≅ (C → A) × (C → B) where
  to   h := (fun c => (h c).1, fun c => (h c).2)
  back := fun (f, g) => fun c => (f c, g c)
  back_to _ := rfl
  to_back := fun (_, _) => rfl
-- #endregion

-- #region exp-congr
/-- Replace base and exponent by isomorphic types. Note `f.back`: the exponent is
an input, so its conversion runs in the other direction. -/
def expCongr (e : A ≅ C) (f : B ≅ D) : (B → A) ≅ (D → C) where
  to   h := fun d => e.to (h (f.back d))
  back k := fun b => e.back (k (f.to b))
  back_to h := by funext b; simp [e.back_to, f.back_to]
  to_back k := by funext d; simp [e.to_back, f.to_back]
-- #endregion

/-! ## The dictionary -/

-- #region and
/-- A proof of "`P` and `Q`" is a pair of proofs. -/
example (P Q : Prop) (p : P) (q : Q) : P ∧ Q := ⟨p, q⟩

/-- 12 is even, and 12 is a multiple of 3. The two witnesses are 6 and 4. -/
theorem twelve : (∃ k, 12 = 2 * k) ∧ (∃ k, 12 = 3 * k) := ⟨⟨6, rfl⟩, ⟨4, rfl⟩⟩
-- #endregion

-- #region or
/-- To prove "`P` or `Q`", choose a side and prove that side. -/
example (P Q : Prop) (p : P) : P ∨ Q := .inl p

/-- To use "`P` or `Q`", be ready for both sides. -/
theorem or_use (P Q R : Prop) (f : P → R) (g : Q → R) : P ∨ Q → R
  | .inl p => f p
  | .inr q => g q
-- #endregion

-- #region modus-ponens
/-- For types: evaluate a function at an argument. -/
def eval : (A → B) × A → B := fun (f, a) => f a

/-- For statements: from "P implies Q" and "P", conclude "Q". -/
theorem modus_ponens (P Q : Prop) : (P → Q) ∧ P → Q := fun ⟨f, p⟩ => f p
-- #endregion

-- #region laws-in-logic
theorem case_law (P Q R : Prop) : (Q ∨ R → P) ↔ (Q → P) ∧ (R → P) :=
  ⟨fun h => ⟨fun q => h (.inl q), fun r => h (.inr r)⟩, fun ⟨f, g⟩ => or_use Q R P f g⟩

theorem curry_law (P Q R : Prop) : (R → Q → P) ↔ (Q ∧ R → P) :=
  ⟨fun f => fun ⟨q, r⟩ => f r q, fun g => fun r => fun q => g ⟨q, r⟩⟩

theorem pair_law (P Q R : Prop) : (R → P ∧ Q) ↔ (R → P) ∧ (R → Q) :=
  ⟨fun h => ⟨fun r => (h r).1, fun r => (h r).2⟩, fun ⟨f, g⟩ => fun r => ⟨f r, g r⟩⟩
-- #endregion

/-! ## Without excluded middle, and with it -/

-- #region not
/-- "Not A" for types: a function into the empty type. -/
abbrev Neg (A : Type) : Type := A → Empty

/-- If you have an `A`, nobody can have a "not A". -/
def notNot : A → Neg (Neg A) := fun a => fun na => na a
-- #endregion

-- #region em
/-- For statements, Lean's library has excluded middle. It rests on an axiom. -/
example (P : Prop) : P ∨ ¬ P := Classical.em P

/-- For types it can only be defined with the same axiom. `noncomputable` admits
that there is no program behind it: you may talk about its value, but not run it. -/
noncomputable def emType (A : Type) : A ⊕ (A → Empty) :=
  open Classical in
  if h : Nonempty A then .inl (choice h) else .inr (fun a => (h ⟨a⟩).elim)
-- #endregion

-- #region decide
/-- Some statements come with a program that decides them. `if` needs one. -/
def parity (n : Nat) : String := if n % 2 = 0 then "even" else "odd"

example : parity 7 = "odd" := rfl

/-- `Decidable P` is the type "a proof of P, or a proof of not P", as data. -/
def decisionSum {P : Prop} : Decidable P → PSum P (¬ P)
  | .isTrue p  => .inl p
  | .isFalse n => .inr n
-- #endregion

-- #region prop-forgets
/-- Data: the sum remembers the tag, so we can ask for it. -/
def side : Unit ⊕ Unit → Bool
  | .inl () => true
  | .inr () => false

/-- Statements: all proofs count as equal, so left and right are the same proof. -/
theorem sides_equal : (Or.inl trivial : True ∨ True) = Or.inr trivial := rfl
-- #endregion

-- #region forget
/-- From data to a statement you can always go... -/
theorem forget : A ⊕ B → Nonempty A ∨ Nonempty B
  | .inl a => .inl ⟨a⟩
  | .inr b => .inr ⟨b⟩
-- #endregion

end Cats.I.L8_2
