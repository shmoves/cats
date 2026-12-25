/-
Lecture 6.2: Functors in programming. Definitions used by the exercises.
-/
import Cats.Category
import Cats.Functor
namespace Cats.L6_2
open Cats

/-! ## One equation, two directions -/

-- #region withTax
/-- A price with 20 % tax added (rounded down). -/
def withTax (n : Nat) : Nat := n + n / 5

/-- What the definition gives us: an equation, for every `n`. -/
theorem withTax_eq (n : Nat) : withTax n = n + n / 5 := rfl
-- #endregion

-- #region refactor
/-- Inlining: read `withTax_eq` from left to right. -/
theorem inline_it (a b : Nat) :
    withTax a + withTax b = (a + a / 5) + (b + b / 5) := by
  rw [withTax_eq a]   -- goal: (a + a / 5) + withTax b = (a + a / 5) + (b + b / 5)
  rw [withTax_eq b]   -- both sides are now the same text, and `rw` closes the goal

/-- Refactoring: read `withTax_eq` from right to left. -/
theorem refactor_it (a b : Nat) :
    (a + a / 5) + (b + b / 5) = withTax a + withTax b := by
  rw [← withTax_eq a]   -- goal: withTax a + (b + b / 5) = withTax a + withTax b
  rw [← withTax_eq b]
-- #endregion

-- #region two-programs
/-- Different programs, equal functions: they agree at every argument. -/
theorem same_function : (fun n : Nat => n + n) = (fun n => 2 * n) := by
  funext n                    -- to compare functions, take an arbitrary argument
  exact (Nat.two_mul n).symm  -- and compare two numbers: n + n = 2 * n
-- #endregion

/-! ## Option (Haskell: Maybe) -/

-- #region mapOption
def mapOption {A B : Type} (f : A → B) : Option A → Option B
  | none   => none
  | some x => some (f x)

/-- The two lines of the definition, as equations. -/
theorem mapOption_none {A B : Type} (f : A → B) :
    mapOption f none = none := rfl
theorem mapOption_some {A B : Type} (f : A → B) (x : A) :
    mapOption f (some x) = some (f x) := rfl
/-- The definition of `id`, as an equation. -/
theorem id_def {A : Type} (x : A) : id x = x := rfl
-- #endregion

-- #region mapOption_id
theorem mapOption_id {A : Type} (m : Option A) : mapOption id m = id m := by
  cases m with                  -- an Option is `none` or `some x`; nothing else
  | none =>
    calc mapOption id none
      _ = none    := by rw [mapOption_none]   -- inline mapOption, first line
      _ = id none := by rw [id_def]           -- refactor: none is id none
  | some x =>
    calc mapOption id (some x)
      _ = some (id x) := by rw [mapOption_some]  -- inline mapOption, second line
      _ = some x      := by rw [id_def]          -- inline id
      _ = id (some x) := by rw [id_def]          -- refactor: some x is id (some x)
-- #endregion

-- #region mapOption_id_short
theorem mapOption_id' {A : Type} (m : Option A) : mapOption id m = id m := by
  cases m <;> rfl
-- #endregion

/-! ## Ad hoc polymorphism: type classes -/

-- #region eqclass
/-- "The type `A` comes with an equality test." -/
class HasEq (A : Type) where
  eqv : A → A → Bool

instance : HasEq Bool where
  eqv a b := if a then b else !b

instance : HasEq Nat where
  eqv m n := Nat.beq m n

/-- Lists: compare element by element, with whatever test `A` has. -/
def eqList {A : Type} [HasEq A] : List A → List A → Bool
  | [],      []      => true
  | x :: xs, y :: ys => HasEq.eqv x y && eqList xs ys
  | _,       _       => false

instance {A : Type} [HasEq A] : HasEq (List A) where
  eqv := eqList

example : HasEq.eqv 3 3 = true := rfl             -- uses the test for Nat
example : HasEq.eqv [1, 2] [1, 3] = false := rfl  -- uses the one for List, which uses Nat's
-- #endregion

-- #region mappable
/-- Haskell's `class Functor f`, in Lean: a type constructor with an `fmap`. No laws yet. -/
class Mappable (F : Type → Type) where
  fmap : {A B : Type} → (A → B) → (F A → F B)

instance : Mappable Option where
  fmap := mapOption
-- #endregion

/-! ## Lists -/

namespace Board
-- #region list
/-- A list is empty, or it has a first element (head) and a remaining list (tail). -/
inductive List (A : Type) where
  | nil  : List A
  | cons : A → List A → List A
-- #endregion
end Board

-- #region mapList
def mapList {A B : Type} (f : A → B) : List A → List B
  | []      => []
  | x :: xs => f x :: mapList f xs

instance : Mappable List where
  fmap := mapList
-- #endregion

-- #region mapList_eqs
theorem mapList_nil {A B : Type} (f : A → B) :
    mapList f [] = [] := rfl
theorem mapList_cons {A B : Type} (f : A → B) (x : A) (xs : List A) :
    mapList f (x :: xs) = f x :: mapList f xs := rfl
-- #endregion

-- #region mapList_id
theorem mapList_id {A : Type} (xs : List A) : mapList id xs = xs := by
  induction xs with
  | nil =>                                  -- base case: the empty list
    rw [mapList_nil]
  | cons x xs ih =>                         -- step.  ih : mapList id xs = xs
    calc mapList id (x :: xs)
      _ = id x :: mapList id xs := by rw [mapList_cons]  -- inline mapList
      _ = x :: mapList id xs    := by rw [id_def]        -- inline id
      _ = x :: xs               := by rw [ih]            -- the induction hypothesis
-- #endregion

-- #region mapList_id_rec
/-- The same proof as a recursive function: it takes a list and returns a proof about it. -/
theorem mapList_id' {A : Type} : (xs : List A) → mapList id xs = xs
  | []      => rfl
  | x :: xs => congrArg (x :: ·) (mapList_id' xs)
-- #endregion

/-! ## Reader: functions out of a fixed type -/

-- #region reader
/-- `Reader R A` is another name for the function type `R → A`. -/
def Reader (R A : Type) : Type := R → A

/-- Given only `R`, it is a type constructor: it still waits for `A`. -/
example : Type → Type := Reader Bool

def mapReader {R A B : Type} (f : A → B) (g : Reader R A) : Reader R B :=
  fun r => f (g r)

/-- `mapReader` is composition, and nothing else. -/
theorem mapReader_eq {R A B : Type} (f : A → B) (g : Reader R A) :
    mapReader f g = f ∘ g := rfl

instance (R : Type) : Mappable (Reader R) where
  fmap := mapReader
-- #endregion

/-! ## With the laws: functors in the sense of category theory -/

-- #region optionFunctor
def optionFunctor : Functor Type Type where
  obj := Option                 -- objects to objects: the type constructor
  map := mapOption              -- arrows to arrows: fmap
  map_id A := by
    funext m                    -- from arrows to elements: test at an arbitrary m
    exact mapOption_id m
  map_comp g f := by
    funext m
    cases m <;> rfl
-- #endregion

-- #region readerFunctor
def readerFunctor (R : Type) : Functor Type Type where
  obj := Reader R
  map := mapReader
  map_id _     := rfl
  map_comp _ _ := rfl
-- #endregion

/-! ## Candidates that are not functors -/

-- #region dropMap
/-- It has the right type for an `fmap`, and forgets everything. -/
def dropMap {A B : Type} (_f : A → B) : Option A → Option B := fun _ => none
-- #endregion

-- #region spyMap
open Classical in
/-- Looks at the *types*: works properly if `A = B`, and forgets everything otherwise.
No program can do this, hence `noncomputable`; as a mathematical function it exists. -/
noncomputable def spyMap {A B : Type} (f : A → B) : Option A → Option B :=
  if A = B then mapOption f else fun _ => none
-- #endregion

/-! ## Trees and containers, for the exercises -/

-- #region tree
/-- A binary tree with a value at every fork. -/
inductive Tree (A : Type) where
  | leaf : Tree A
  | node : Tree A → A → Tree A → Tree A
-- #endregion

-- #region container
/-- A container is described by its shapes, and for each shape the positions in it. -/
structure Container where
  Shape : Type
  Pos   : Shape → Type

/-- A filled container: choose a shape `s`, and put an `A` at every position of `s`. -/
def Container.Filled (c : Container) (A : Type) : Type :=
  (s : c.Shape) × (c.Pos s → A)

/-- Mapping keeps the shape and changes what is at each position. -/
def Container.map (c : Container) {A B : Type} (f : A → B) :
    c.Filled A → c.Filled B :=
  fun ⟨s, content⟩ => ⟨s, f ∘ content⟩

/-- Every container is a functor, and there is nothing to prove. -/
def Container.functor (c : Container) : Functor Type Type where
  obj := c.Filled
  map := c.map
  map_id _     := rfl
  map_comp _ _ := rfl
-- #endregion

end Cats.L6_2
