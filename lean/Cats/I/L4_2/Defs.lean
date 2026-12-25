/-
Lecture 4.2: Products. Definitions used by the exercises.
-/
import Cats.I.L4_1.Defs
namespace Cats.I.L4_2
open Cats Cats.I.L2_1
open Cats.I.L4_1 (Op NatLe)

universe u v

/-! ## The opposite category (`Op` is from Lecture 4.1) -/

section
variable {Obj : Type u} [Category.{u, v} Obj]

-- #region op-arrow
/-- `f : A ⟶ B`, regarded as an arrow of the opposite category. Nothing is computed. -/
def opArrow {A B : Obj} (f : A ⟶ B) : (⟨B⟩ : Op Obj) ⟶ (⟨A⟩ : Op Obj) := f

/-- The rule from the board: (g after f)ᵒᵖ is fᵒᵖ after gᵒᵖ. -/
theorem op_comp {A B C : Obj} (g : B ⟶ C) (f : A ⟶ B) :
    opArrow (g ⊚ f) = opArrow f ⊚ opArrow g := rfl
-- #endregion

/-! ## Products. No elements anywhere in this part. -/

-- #region candidate
/-- The pattern: an object together with an arrow to `A` and an arrow to `B`. -/
structure Candidate (A B : Obj) where
  obj : Obj
  p   : obj ⟶ A
  q   : obj ⟶ B
-- #endregion

-- #region factorises
/-- `m` explains the arrows of `c'` by those of `c`: both triangles commute. -/
def Factorises {A B : Obj} (c' c : Candidate A B) (m : c'.obj ⟶ c.obj) : Prop :=
  c.p ⊚ m = c'.p ∧ c.q ⊚ m = c'.q
-- #endregion

-- #region product
/-- Existence: every candidate has a factorising arrow into `c`. -/
def HasMediators {A B : Obj} (c : Candidate A B) : Prop :=
  ∀ c' : Candidate A B, ∃ m : c'.obj ⟶ c.obj, Factorises c' c m

/-- Uniqueness: no candidate has two different ones. -/
def MediatorsUnique {A B : Obj} (c : Candidate A B) : Prop :=
  ∀ (c' : Candidate A B) (m n : c'.obj ⟶ c.obj),
    Factorises c' c m → Factorises c' c n → m = n

/-- A product of `A` and `B` is a candidate with both properties. -/
def IsProduct {A B : Obj} (c : Candidate A B) : Prop :=
  HasMediators c ∧ MediatorsUnique c
-- #endregion

end

/-! ## Candidates in the category of types -/

-- #region pair
/-- The pair type with its two projections. `A × B` is Lean's type of pairs. -/
def pair (A B : Type) : Candidate (Obj := Type) A B where
  obj := A × B
  p   := fun (a, _) => a
  q   := fun (_, b) => b
-- #endregion

-- #region pretenders
/-- "Hey, I have projections too!" -/
def tooSmall : Candidate (Obj := Type) Int Bool where
  obj := Int
  p   := fun x => x
  q   := fun _ => true

def tooBig : Candidate (Obj := Type) Int Bool where
  obj := Int × Int × Bool
  p   := fun (x, _, _) => x
  q   := fun (_, _, b) => b

/-- How the pair type explains them. -/
def fromSmall : tooSmall.obj → Int × Bool := fun x => (x, true)
def fromBig   : tooBig.obj   → Int × Bool := fun (x, _, b) => (x, b)

example : Factorises tooSmall (pair Int Bool) fromSmall := ⟨rfl, rfl⟩
example : Factorises tooBig   (pair Int Bool) fromBig   := ⟨rfl, rfl⟩
-- #endregion

-- #region halves
/-- The natural numbers, with "half" and "is it even?" as projections. No pairs in sight. -/
def halves : Candidate (Obj := Type) Nat Bool where
  obj := Nat
  p   := fun n => n / 2
  q   := fun n => n % 2 == 0
-- #endregion

/-! ## An order as a category (`NatLe` is from Lecture 4.1) -/

-- #region minimum
/-- The smaller of two numbers, with the proofs that it is below both. -/
def minimum (a b : NatLe) : Candidate a b where
  obj := ⟨min a.n b.n⟩
  p   := ⟨Nat.min_le_left a.n b.n⟩
  q   := ⟨Nat.min_le_right a.n b.n⟩
-- #endregion

end Cats.I.L4_2
