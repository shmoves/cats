/-
Lecture 5.2: Algebraic data types. Definitions used by the exercises.
-/
import Cats.I.L2_1.Defs
namespace Cats.I.L5_2
open Cats Cats.I.L2_1

/-! ## Isomorphisms as data -/

-- #region iso
/-- Everything needed to go from `A` to `B` and back without loss. -/
structure Iso (A B : Type) where
  to      : A → B
  back    : B → A
  back_to : ∀ a, back (to a) = a      -- first round trip, starting in A
  to_back : ∀ b, to (back b) = b      -- second round trip, starting in B

/-- `A ≅ B` is the type of isomorphisms from `A` to `B`. -/
scoped infix:25 " ≅ " => Iso
-- #endregion

-- #region iso-is-iso
/-- The arrow `e.to` is an isomorphism in the sense of Lecture 2.1. -/
theorem Iso.isIso {A B : Type} (e : A ≅ B) : IsIso (Obj := Type) e.to :=
  ⟨e.back, funext e.back_to, funext e.to_back⟩
-- #endregion

variable {A B C D : Type}

-- #region equivalence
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
-- #endregion

-- #region congr
/-- Replace both parts of a product by isomorphic types. -/
def prodCongr (e : A ≅ C) (f : B ≅ D) : A × B ≅ C × D where
  to   := fun (a, b) => (e.to a, f.to b)
  back := fun (c, d) => (e.back c, f.back d)
  back_to := fun (a, b) => by simp [e.back_to, f.back_to]
  to_back := fun (c, d) => by simp [e.to_back, f.to_back]

/-- Replace both parts of a sum by isomorphic types. -/
def sumCongr (e : A ≅ C) (f : B ≅ D) : A ⊕ B ≅ C ⊕ D where
  to   | .inl a => .inl (e.to a)
       | .inr b => .inr (f.to b)
  back | .inl c => .inl (e.back c)
       | .inr d => .inr (f.back d)
  back_to | .inl a => by simp [e.back_to]
          | .inr b => by simp [f.back_to]
  to_back | .inl c => by simp [e.to_back]
          | .inr d => by simp [f.to_back]
-- #endregion

/-! ## Laws of the product and the sum -/

-- #region swap
def swap : A × B → B × A := fun (a, b) => (b, a)

def prodComm : A × B ≅ B × A where
  to   := swap
  back := swap
  back_to := fun (_, _) => rfl
  to_back := fun (_, _) => rfl
-- #endregion

-- #region adapter
def describe : Nat × Bool → String :=
  fun (n, b) => s!"{n} is {if b then "even" else "odd"}"

example : describe (4, true) = "4 is even" := rfl
example : (describe ∘ swap) (true, 4) = "4 is even" := rfl
-- #endregion

-- #region prod-unit
def prodUnit : A × Unit ≅ A where
  to   := fun (a, _) => a       -- forget the ()
  back := fun a => (a, ())      -- put it back: there is only one to choose from
  back_to := fun (_, ()) => rfl
  to_back := fun _ => rfl
-- #endregion

-- #region sum-comm
def sumComm : A ⊕ B ≅ B ⊕ A where
  to   | .inl a => .inr a
       | .inr b => .inl b
  back | .inl b => .inr b
       | .inr a => .inl a
  back_to | .inl _ => rfl
          | .inr _ => rfl
  to_back | .inl _ => rfl
          | .inr _ => rfl
-- #endregion

-- #region three
/-- Three alternatives, without nesting. -/
inductive Three (A B C : Type) where
  | left   (a : A)
  | middle (b : B)
  | right  (c : C)

def threeNested : Three A B C ≅ (A ⊕ B) ⊕ C where
  to   | .left a   => .inl (.inl a)
       | .middle b => .inl (.inr b)
       | .right c  => .inr c
  back | .inl (.inl a) => .left a
       | .inl (.inr b) => .middle b
       | .inr c        => .right c
  back_to | .left _ | .middle _ | .right _ => rfl
  to_back | .inl (.inl _) | .inl (.inr _) | .inr _ => rfl
-- #endregion

/-! ## Familiar types as sums -/

-- #region two
def twoBool : Unit ⊕ Unit ≅ Bool where
  to   | .inl () => true
       | .inr () => false
  back | true  => .inl ()
       | false => .inr ()
  back_to | .inl () => rfl
          | .inr () => rfl
  to_back | true  => rfl
          | false => rfl
-- #endregion

-- #region maybe
def optionSum : Option A ≅ Unit ⊕ A where
  to   | none   => .inl ()
       | some a => .inr a
  back | .inl () => none
       | .inr a  => some a
  back_to | none   => rfl
          | some _ => rfl
  to_back | .inl () => rfl
          | .inr _  => rfl
-- #endregion

/-! ## Lists -/

-- #region list
inductive MyList (A : Type) where
  | nil
  | cons (head : A) (tail : MyList A)
-- #endregion

-- #region pow
/-- `Pow A n` is `A × A × ⋯ × A × Unit` with `n` factors `A`: lists of length exactly `n`. -/
def Pow (A : Type) : Nat → Type
  | 0     => Unit
  | n + 1 => A × Pow A n
-- #endregion

-- #region upto
/-- Put `Empty` in for the unknown, then apply "`1 + A × _`" `n` times.
The result is the type of lists with fewer than `n` elements. -/
def Shorter (A : Type) : Nat → Type
  | 0     => Empty
  | n + 1 => Unit ⊕ (A × Shorter A n)
-- #endregion

end Cats.I.L5_2
