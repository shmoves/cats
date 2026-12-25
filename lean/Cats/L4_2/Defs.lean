/-
Lecture 4.2: Products. Definitions used by the exercises.
-/
import Cats.Category
import Cats.L2_1.Defs
namespace Cats.L4_2
open Cats Cats.L2_1

universe u v

/-! ## The opposite category -/

section
variable {Obj : Type u} [Category.{u, v} Obj]

-- #region op
/-- The objects of the opposite category: the old objects, in a wrapper.
`⟨A⟩ : Op Obj` puts `A` in, and `X.unop` takes it out again. -/
structure Op (Obj : Type u) where
  unop : Obj

/-- Same objects, every arrow turned around, composition in the other order. -/
instance opCategory : Category.{u, v} (Op Obj) where
  Hom X Y  := Y.unop ⟶ X.unop
  id X     := 𝟙 X.unop
  comp g f := Category.comp (Obj := Obj) f g       -- note the swap
  id_comp f     := Category.comp_id (Obj := Obj) f
  comp_id f     := Category.id_comp (Obj := Obj) f
  assoc h g f   := (Category.assoc (Obj := Obj) f g h).symm
-- #endregion

-- #region op-arrow
/-- `f : A ⟶ B`, regarded as an arrow of the opposite category. Nothing is computed. -/
def opArrow {A B : Obj} (f : A ⟶ B) : (⟨B⟩ : Op Obj) ⟶ (⟨A⟩ : Op Obj) := f

/-- The rule from the board: (g after f)ᵒᵖ is fᵒᵖ after gᵒᵖ. -/
theorem op_comp {A B C : Obj} (g : B ⟶ C) (f : A ⟶ B) :
    opArrow (g ⊚ f) = opArrow f ⊚ opArrow g := rfl
-- #endregion

-- #region terminal
/-- From every object there is an arrow to `T`, and any two such arrows are equal. -/
def IsTerminal (T : Obj) : Prop :=
  (∀ X : Obj, Nonempty (X ⟶ T)) ∧ (∀ (X : Obj) (f g : X ⟶ T), f = g)

/-- To every object there is an arrow from `I`, and any two such arrows are equal. -/
def IsInitial (I : Obj) : Prop :=
  (∀ X : Obj, Nonempty (I ⟶ X)) ∧ (∀ (X : Obj) (f g : I ⟶ X), f = g)

/-- "An initial object is a terminal object of the opposite category." -/
theorem initial_iff_op_terminal (I : Obj) :
    IsInitial I ↔ IsTerminal (⟨I⟩ : Op Obj) :=
  ⟨fun h => ⟨fun X => h.1 X.unop, fun X => h.2 X.unop⟩,
   fun h => ⟨fun X => h.1 ⟨X⟩,    fun X => h.2 ⟨X⟩⟩⟩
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

/-! ## An order as a category -/

-- #region nat-order
/-- The natural numbers as objects; an arrow `m ⟶ n` is a proof of `m ≤ n` in a box. -/
structure NatLe where
  val : Nat

instance : Category NatLe where
  Hom m n  := PLift (m.val ≤ n.val)
  id m     := ⟨Nat.le_refl m.val⟩
  comp g f := ⟨Nat.le_trans f.down g.down⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- The smaller of two numbers, with the proofs that it is below both. -/
def minimum (a b : NatLe) : Candidate a b where
  obj := ⟨min a.val b.val⟩
  p   := ⟨Nat.min_le_left a.val b.val⟩
  q   := ⟨Nat.min_le_right a.val b.val⟩
-- #endregion

end Cats.L4_2
