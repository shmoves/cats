/-
Lecture II 4.1: Representable functors. Definitions used by the exercises.
-/
import Cats.Hom
import Cats.NatTrans
import Cats.I.L2_1.Defs
namespace Cats.II.L4_1
open Cats

universe u

variable {C : Type u} [Category.{u, 0} C]

/-! ## Representable functors, in any category -/

-- #region representation
/-- A way of seeing `F` as "arrows out of `rep`": two natural transformations that undo each other. -/
structure Representation (F : Functor C Type) where
  rep : C
  tabulate : NatTrans (homFrom rep) F
  index : NatTrans F (homFrom rep)
  index_tabulate : ∀ (x : C) (h : rep ⟶ x), index.app x (tabulate.app x h) = h
  tabulate_index : ∀ (x : C) (t : F.obj x), tabulate.app x (index.app x t) = t

/-- `F` is representable if there is such a way. -/
def Representable (F : Functor C Type) : Prop := Nonempty (Representation F)
-- #endregion

-- #region hom-representable
/-- Every hom-functor is representable: it represents itself, and both conversions do nothing. -/
def homRepresentation (a : C) : Representation (homFrom a) where
  rep := a
  tabulate := NatTrans.id _
  index := NatTrans.id _
  index_tabulate _ _ := rfl
  tabulate_index _ _ := rfl
-- #endregion

-- #region table-of-keys
/-- The table in which every place contains its own key. -/
def Representation.keys {F : Functor C Type} (R : Representation F) : F.obj R.rep :=
  R.tabulate.app R.rep (𝟙 R.rep)

/-- Every other table is this one with an arrow mapped over it. -/
theorem Representation.tabulate_eq {F : Functor C Type} (R : Representation F) (x : C)
    (h : R.rep ⟶ x) : R.tabulate.app x h = F.map h R.keys := by
  have sq := congrFun (R.tabulate.naturality h) (𝟙 R.rep)
  calc R.tabulate.app x h
      = R.tabulate.app x (h ⊚ 𝟙 R.rep) := by rw [Category.comp_id]
    _ = F.map h R.keys                 := sq.symm
-- #endregion

/-! ## Functors on types -/

-- #region functors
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

/-- Pairs with both parts of the same type. -/
def pairF : Functor Type Type where
  obj A := A × A
  map f := fun p => (f p.1, f p.2)
  map_id _ := rfl
  map_comp _ _ := rfl
-- #endregion

-- #region reader-hom
/-- On types, the hom-functor of `R` is `Reader R`: functions out of `R`, mapped by composition. -/
example (R A : Type) : (homFrom R).obj A = (R → A) := rfl
example (R A B : Type) (f : A → B) (g : R → A) :
    (homFrom R).map (A := A) (B := B) f g = f ∘ g := rfl
-- #endregion

-- #region first-three
/-- From functions to lists there are natural transformations, such as this one. -/
def firstThree : NatTrans (homFrom Nat) listF where
  app _ := fun f => [f 0, f 1, f 2]
  naturality _ := rfl
-- #endregion

-- #region one-shape
/-- A representable functor has at most one value of type `F Unit`. -/
theorem one_shape {F : Functor Type Type} (R : Representation F) (s t : F.obj Unit) : s = t := by
  -- both become functions into `Unit`, and all of those are equal
  have same : R.index.app Unit s = R.index.app Unit t := by
    funext r
    rfl
  calc s = R.tabulate.app Unit (R.index.app Unit s) := (R.tabulate_index Unit s).symm
    _ = R.tabulate.app Unit (R.index.app Unit t)    := by rw [same]
    _ = t                                           := R.tabulate_index Unit t

theorem list_not_representable : ¬ Representable listF := by
  intro ⟨R⟩
  have h : ([] : List Unit) = [()] := one_shape R [] [()]
  contradiction
-- #endregion

/-! ## The class on the board -/

-- #region board-class
/-- The class from the lecture: a key type and two polymorphic functions. No laws. -/
class BoardRepresentable (F : Type → Type) where
  Rep : Type
  tabulate : {A : Type} → (Rep → A) → F A
  index : {A : Type} → F A → (Rep → A)
-- #endregion

-- #region impostor
/-- Lean accepts this, and so would Haskell. But `List` is not representable. -/
instance : BoardRepresentable List where
  Rep := Empty
  tabulate _ := []
  index _ := fun r => nomatch r
-- #endregion

/-! ## Streams -/

-- #region stream
/-- An endless sequence, given by the rule for its entries. -/
def Stream (A : Type) : Type := Nat → A

namespace Stream
variable {A : Type}

def head (s : Stream A) : A := s 0
def tail (s : Stream A) : Stream A := fun n => s (n + 1)

/-- Put `a` in front of `s`. -/
def cons (a : A) (s : Stream A) : Stream A
  | 0     => a
  | n + 1 => s n

/-- Every stream is its head in front of its tail. -/
theorem cons_head_tail (s : Stream A) : cons s.head s.tail = s := by
  funext n
  cases n <;> rfl
end Stream
-- #endregion

-- #region stream-tabulate
/-- In Lean this is only a change of name. -/
def tabulate {A : Type} (f : Nat → A) : Stream A := f

/-- It satisfies the equation from the board: head `f 0`, then the shifted function. -/
theorem tabulate_eq {A : Type} (f : Nat → A) :
    tabulate f = Stream.cons (f 0) (tabulate (fun n => f (n + 1))) := by
  funext n
  cases n <;> rfl
-- #endregion

-- #region stream-index
/-- As on the board: at 0 take the head, otherwise look in the tail for `n - 1`. -/
def index {A : Type} (s : Stream A) : Nat → A
  | 0     => s.head
  | n + 1 => index s.tail n
-- #endregion

-- #region stream-laws
theorem index_tabulate {A : Type} (f : Nat → A) (n : Nat) : index (tabulate f) n = f n := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => exact ih (fun k => f (k + 1))   -- the claim for the shifted function

theorem tabulate_index {A : Type} (s : Stream A) : tabulate (index s) = s := by
  funext n
  exact index_tabulate s n
-- #endregion

/-! ## Counting the work -/

-- #region fib-slow
/-- The value of the n-th Fibonacci number, and how many calls were made to get it. -/
def fibSlow : Nat → Nat × Nat
  | 0     => (0, 1)
  | 1     => (1, 1)
  | n + 2 =>
    let a := fibSlow (n + 1)
    let b := fibSlow n
    (a.1 + b.1, a.2 + b.2 + 1)
-- #endregion

-- #region fib-table
/-- The table with entries n, n-1, …, 0, and how many entries were computed to fill it. -/
def fibTable : Nat → List Nat × Nat
  | 0     => ([0], 1)
  | 1     => ([1, 0], 2)
  | n + 2 =>
    let t := fibTable (n + 1)
    match t.1 with
    | a :: b :: rest => ((a + b) :: a :: b :: rest, t.2 + 1)
    | other          => (other, t.2)   -- does not happen
-- #endregion

-- #region fib-run
example : fibSlow 10  = (55, 177) := by decide
example : fibTable 10 = ([55, 34, 21, 13, 8, 5, 3, 2, 1, 1, 0], 11) := by decide
-- #endregion

-- #region ask
/-- Answer all questions by calling `f` each time. Result: the answers, and the number of calls. -/
def askDirect {A : Type} (f : Nat → A) (questions : List Nat) : List A × Nat :=
  (questions.map f, questions.length)

/-- First tabulate `f` at 0, …, size-1. Then only look things up. -/
def askTable {A : Type} (f : Nat → A) (size : Nat) (questions : List (Fin size)) : List A × Nat :=
  let table : Vector A size := Vector.ofFn (fun k => f k)
  (questions.map (fun q => table[q]), size)
-- #endregion

-- #region ask-same
/-- The answers agree, for every function and every list of questions. -/
theorem ask_same {A : Type} (f : Nat → A) (size : Nat) (questions : List (Fin size)) :
    (askTable f size questions).1 = (askDirect f (questions.map Fin.val)).1 := by
  simp [askTable, askDirect]
-- #endregion

/-! ## Where naturality matters -/

-- #region switch
/-- One object, and two arrows: the identity (`false`) and a button `true` with `true ⊚ true = id`. -/
inductive Button where
  | dot

instance : Category Button where
  Hom _ _ := Bool
  id _ := false
  comp g f := g ^^ f
  id_comp f := by cases f <;> rfl
  comp_id f := by cases f <;> rfl
  assoc h g f := by cases h <;> cases g <;> cases f <;> rfl

/-- Two values, and pressing the button swaps them. -/
def swapF : Functor Button Type where
  obj _ := Bool
  map s := fun b => s ^^ b
  map_id _ := by funext b; cases b <;> rfl
  map_comp g f := by funext b; cases g <;> cases f <;> cases b <;> rfl

/-- Two values, and pressing the button does nothing. -/
def stillF : Functor Button Type where
  obj _ := Bool
  map _ := fun b => b
  map_id _ := rfl
  map_comp _ _ := rfl
-- #endregion

/-! ## For the exercises -/

-- #region nonempty
/-- Lists with at least one element: a head and a list. -/
def nonEmptyF : Functor Type Type where
  obj A := A × List A
  map f := fun p => (f p.1, p.2.map f)
  map_id _ := by funext p; exact Prod.ext rfl (List.map_id p.2)
  map_comp g f := by
    funext p
    exact Prod.ext rfl (List.map_map (g := g) (f := f) (l := p.2)).symm
-- #endregion

-- #region tree
/-- An endless binary tree with an `A` at every node, given by the rule for its entries.
A key is a list of turns, from the root downwards: `false` is left, `true` is right. -/
def Tree (A : Type) : Type := List Bool → A

namespace Tree
variable {A : Type}
def root (t : Tree A) : A := t []
def left (t : Tree A) : Tree A := fun p => t (false :: p)
def right (t : Tree A) : Tree A := fun p => t (true :: p)
end Tree
-- #endregion

end Cats.II.L4_1
