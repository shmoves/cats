/-
Lecture 9.1: Natural transformations. Definitions used by the exercises.
-/
import Cats.NatTrans
import Cats.I.L2_1.Defs
namespace Cats.I.L9_1
open Cats

universe u₁ v₁ u₂ v₂

/-! ## The functors of this chapter -/

-- #region functors
/-- `Option` and `List` as functors from types to types, with the usual `map`. -/
def optionF : Functor Type Type where
  obj := Option
  map := Option.map
  map_id _ := by funext m; cases m <;> rfl
  map_comp _ _ := by funext m; cases m <;> rfl

def listF : Functor Type Type where
  obj := List
  map := List.map
  map_id _ := by funext xs; exact List.map_id xs
  map_comp g f := by funext xs; exact (List.map_map (g := g) (f := f) (l := xs)).symm

/-- Always the type `K`. Mapping over it does nothing, because there is no `A` inside. -/
def constF (K : Type) : Functor Type Type where
  obj _ := K
  map _ := fun k => k
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Functions out of a fixed `R` (Lecture 6.2). Mapping is composition. -/
def readerF (R : Type) : Functor Type Type where
  obj A := R → A
  map f := fun g r => f (g r)
  map_id _ := rfl
  map_comp _ _ := rfl
-- #endregion

/-! ## safeHead -/

-- #region safeHead
def safeHead {A : Type} : List A → Option A
  | []     => none
  | x :: _ => some x
-- #endregion

-- #region component
example : safeHead (A := Nat) [7, 8] = some 7 := rfl
example : safeHead (A := String) ["cat", "dog"] = some "cat" := rfl
-- #endregion

-- #region safeHead_natural
/-- First map, then take the head = first take the head, then map. -/
theorem safeHead_natural {A B : Type} (f : A → B) (xs : List A) :
    safeHead (List.map f xs) = Option.map f (safeHead xs) := by
  cases xs with
  | nil =>
    calc safeHead (List.map f [])
        = safeHead []                       := rfl  -- inline map
      _ = none                              := rfl  -- inline safeHead
      _ = Option.map f none                 := rfl  -- refactor with map for Option
      _ = Option.map f (safeHead [])        := rfl  -- refactor with safeHead
  | cons x xs =>
    calc safeHead (List.map f (x :: xs))
        = safeHead (f x :: List.map f xs)   := rfl  -- inline map
      _ = some (f x)                        := rfl  -- inline safeHead
      _ = Option.map f (some x)             := rfl  -- refactor with map for Option
      _ = Option.map f (safeHead (x :: xs)) := rfl  -- refactor with safeHead
-- #endregion

-- #region safeHeadNat
/-- The whole transformation: every component, together with the proof about all squares. -/
def safeHeadNat : NatTrans listF optionF where
  app _ := safeHead
  naturality f := by
    funext xs                            -- from arrows to elements
    exact (safeHead_natural f xs).symm
-- #endregion

/-! ## A family that is not natural -/

-- #region oddFamily
open Classical in
/-- Reverse lists of numbers, and leave all other lists alone. -/
noncomputable def oddFamily (A : Type) : List A → List A :=
  fun xs => if A = Nat then xs.reverse else xs
-- #endregion

-- #region oddFamily_not_natural
theorem bool_ne_nat : Bool ≠ Nat := by
  intro h
  have two : ∀ a b c : Bool, a = b ∨ b = c ∨ a = c := by decide
  rw [h] at two
  have := two 0 1 2
  contradiction

/-- No natural transformation has these components. The square of `toNat` breaks. -/
theorem oddFamily_not_natural :
    ¬ ∃ α : NatTrans listF listF, ∀ A, α.app A = oddFamily A := by
  intro ⟨α, h⟩
  have sq := congrFun (α.naturality Bool.toNat) [false, true]
  rw [h Bool, h Nat] at sq
  -- left: leave alone, then map. right: map, then reverse.
  have l : oddFamily Bool [false, true] = [false, true] := by simp [oddFamily, bool_ne_nat]
  have r : oddFamily Nat [0, 1] = [1, 0] := by simp [oddFamily]
  have sq' : List.map Bool.toNat (oddFamily Bool [false, true]) = oddFamily Nat [0, 1] := sq
  rw [l, r] at sq'
  exact absurd sq' (by decide)
-- #endregion

/-! ## More polymorphic functions -/

-- #region singleton-length
/-- A value becomes a list with one element. The source is the identity functor. -/
def singletonNat : NatTrans (Functor.id Type) listF where
  app _ := fun x => [x]
  naturality _ := rfl

/-- The length of a list. The target is a constant functor. -/
def lengthNat : NatTrans listF (constF Nat) where
  app _ := List.length
  naturality f := by
    funext xs
    exact (List.length_map f).symm
-- #endregion

-- #region returnNat
/-- `some` as a natural transformation. This is `return` for `Option`. -/
def someNat : NatTrans (Functor.id Type) optionF where
  app _ := some
  naturality _ := rfl
-- #endregion

/-! ## Naturality in Set decides nearly everything -/

-- #region id_to_list
/-- A natural transformation from the identity to lists is fixed by one list of dots. -/
theorem id_to_list (α : NatTrans (Functor.id Type) listF) (A : Type) (x : A) :
    α.app A x = List.map (fun _ : Unit => x) (α.app Unit ()) :=
  (congrFun (α.naturality (A := Unit) (B := A) (fun _ => x)) ()).symm
-- #endregion

/-! ## Natural isomorphisms -/

-- #region nat-iso
/-- `α` is a natural isomorphism if some natural `β` undoes it at every object. -/
def IsNatIso {C : Type u₁} [Category.{u₁, v₁} C] {D : Type u₂} [Category.{u₂, v₂} D]
    {F G : Functor C D} (α : NatTrans F G) : Prop :=
  ∃ β : NatTrans G F, ∀ A, β.app A ⊚ α.app A = 𝟙 (F.obj A) ∧ α.app A ⊚ β.app A = 𝟙 (G.obj A)
-- #endregion

-- #region switch
/-- One object, and two arrows: the identity (`false`) and a switch `true` with `true ⊚ true = id`. -/
inductive Switch where
  | dot

instance : Category Switch where
  Hom _ _ := Bool
  id _ := false
  comp g f := g ^^ f
  id_comp f := by cases f <;> rfl
  comp_id f := by cases f <;> rfl
  assoc h g f := by cases h <;> cases g <;> cases f <;> rfl

/-- The switch swaps the two values of `Bool`. -/
def swapF : Functor Switch Type where
  obj _ := Bool
  map s := fun b => s ^^ b
  map_id _ := by funext b; cases b <;> rfl
  map_comp g f := by funext b; cases g <;> cases f <;> cases b <;> rfl

/-- The same object, but the switch does nothing. -/
def stillF : Functor Switch Type where
  obj _ := Bool
  map _ := fun b => b
  map_id _ := rfl
  map_comp _ _ := rfl
-- #endregion

/-! ## For the exercises -/

-- #region sortNat
def insert (n : Nat) : List Nat → List Nat
  | []      => [n]
  | m :: ms => if n ≤ m then n :: m :: ms else m :: insert n ms

/-- Sort a list of numbers. -/
def sortNat : List Nat → List Nat
  | []      => []
  | n :: ns => insert n (sortNat ns)
-- #endregion

-- #region byLength
/-- Reverse the list if its length has the property `p`. The elements are not consulted. -/
def reverseIf (p : Nat → Bool) {A : Type} (xs : List A) : List A :=
  if p xs.length then xs.reverse else xs
-- #endregion

end Cats.I.L9_1
