/-
Lecture 3.2: Kleisli category. Definitions used by the exercises.
-/
import Cats.Category
import Cats.I.L2_1.Defs
namespace Cats.I.L3_2
open Cats

/-! ## Subsets of a fixed type, ordered by inclusion -/

-- #region sub
/-- A subset of `U`, given by the question "is `x` in it?". -/
def Sub (U : Type) : Type := U → Prop

/-- `S ⊆ T`: every element of `S` is an element of `T`. -/
def Sub.Incl {U : Type} (S T : Sub U) : Prop := ∀ x, S x → T x
-- #endregion

/-! ## Three ways to keep a log -/

-- #region log-global
/-- Version 1: a shared, mutable log. The effect shows up in the type, as `IO`. -/
def negateGlobal (log : IO.Ref String) (x : Bool) : IO Bool := do
  log.modify (fun old => old ++ "not ")
  return !x
-- #endregion

-- #region log-threaded
/-- Version 2: the log so far comes in, and the longer log goes out. -/
def negateThreaded (x : Bool) (log : String) : Bool × String :=
  (!x, log ++ "not ")
-- #endregion

-- #region log-returned
/-- Version 3: return the answer, paired with this function's own message. -/
def negate (x : Bool) : Bool × String := (!x, "not ")
-- #endregion

-- #region is-even
def isEven (n : Nat) : Bool × String := (n % 2 == 0, "isEven ")
-- #endregion

/-! ## Composition -/

-- #region compose-plain
/-- Ordinary composition, written the way the lecture writes it: first `f`, then `g`. -/
def composePlain {A B C : Type} (f : A → B) (g : B → C) : A → C :=
  fun x =>
    let p1 := f x
    let p2 := g p1
    p2
-- #endregion

-- #region compose
/-- Composition of functions that return a value paired with a log. -/
def compose {A B C : Type} (f : A → B × String) (g : B → C × String) : A → C × String :=
  fun x =>
    let p1 := f x
    let p2 := g p1.1
    (p2.1, p1.2 ++ p2.2)
-- #endregion

-- #region is-odd
def isOdd : Nat → Bool × String := compose isEven negate

#guard isOdd 3 == (true, "isEven not ")
#guard isOdd 4 == (false, "isEven not ")
-- #endregion

/-! ## Any monoid will do -/

-- #region monoid
/-- A set with an associative operation and a unit (Lecture 3.1). -/
class Monoid (M : Type) where
  op   : M → M → M
  unit : M
  assoc      : ∀ x y z, op (op x y) z = op x (op y z)
  unit_left  : ∀ x, op unit x = x
  unit_right : ∀ x, op x unit = x

/-- Strings with concatenation and the empty string. -/
instance : Monoid String where
  op x y := x ++ y
  unit   := ""
  assoc _ _ _  := String.append_assoc
  unit_left _  := String.empty_append
  unit_right _ := String.append_empty

/-- Lists of log entries. -/
instance {E : Type} : Monoid (List E) where
  op x y := x ++ y
  unit   := []
  assoc  := List.append_assoc
  unit_left  := List.nil_append
  unit_right := List.append_nil
-- #endregion

-- #region writer
/-- The objects of the new category: the same types as before, under a new name.
The name lets Lean know which arrows we mean. -/
def Writer (_M : Type) : Type 1 := Type

instance writerCategory (M : Type) [Monoid M] : Category (Writer M) where
  Hom  := fun (A B : Type) => A → B × M
  id   := fun (A : Type) (a : A) => (a, Monoid.unit)
  comp g f := fun a => ((g (f a).1).1, Monoid.op (f a).2 (g (f a).1).2)
  id_comp f := by          -- 𝟙 ⊚ f = f
    funext a
    show ((f a).1, Monoid.op (f a).2 Monoid.unit) = f a
    rw [Monoid.unit_right]
  comp_id f := by          -- f ⊚ 𝟙 = f
    funext a
    show ((f a).1, Monoid.op Monoid.unit (f a).2) = f a
    rw [Monoid.unit_left]
  assoc h g f := by        -- (h ⊚ g) ⊚ f = h ⊚ (g ⊚ f)
    funext a
    exact Prod.ext rfl (Monoid.assoc _ _ _).symm
-- #endregion

-- #region writer-use
/-- `A ⇝ B`: an arrow from `A` to `B` in the new category, with strings as logs. -/
infixr:10 " ⇝ " => Category.Hom (Obj := Writer String)

/-- The same functions as before, now declared as arrows of the new category. -/
def isEvenK : Nat  ⇝ Bool := isEven
def negateK : Bool ⇝ Bool := negate

/-- `⊚` between them is `compose`, with the later function on the left. -/
example : negateK ⊚ isEvenK = compose isEven negate := rfl
-- #endregion

-- #region wcomp
/-- The composition recipe for an arbitrary operation `op`, with no laws assumed. -/
def wcomp {M A B C : Type} (op : M → M → M) (g : B → C × M) (f : A → B × M) : A → C × M :=
  fun a => ((g (f a).1).1, op (f a).2 (g (f a).1).2)
-- #endregion

-- #region quiet
/-- An ordinary function, turned into an embellished one that logs nothing. -/
def quiet {A B : Type} (f : A → B) : A ⇝ B :=
  fun a => (f a, "")
-- #endregion

-- #region extend
/-- From "returns its own message" to "takes the log so far and appends to it". -/
def extend {A B : Type} (f : A → B × String) : A × String → B × String :=
  fun (a, log) => ((f a).1, log ++ (f a).2)
-- #endregion

/-! ## Another embellishment: maybe there is no answer -/

-- #region option
/-- The square root, if `n` is a perfect square. -/
def root (n : Nat) : Option Nat :=
  (List.range (n + 1)).find? (fun r => r * r == n)

/-- 12 divided by `n`, if it comes out even. -/
def twelveOver (n : Nat) : Option Nat :=
  if n ≠ 0 ∧ 12 % n = 0 then some (12 / n) else none

/-- Composition: if the first function has no answer, stop. -/
def optComp {A B C : Type} (g : B → Option C) (f : A → Option B) : A → Option C :=
  fun a => match f a with
    | none   => none
    | some b => g b

#guard optComp twelveOver root 9  == some 4   -- 9 ↦ 3 ↦ 4
#guard optComp twelveOver root 10 == none     -- 10 has no root
#guard optComp twelveOver root 25 == none     -- 25 ↦ 5, and 5 does not divide 12
-- #endregion

-- #region fish
/-- Lean's library has this composition built in, first function on the left. -/
example : (root >=> twelveOver) = optComp twelveOver root := by
  funext n
  show (root n).bind twelveOver = optComp twelveOver root n
  unfold optComp
  cases root n <;> rfl

/-- And a `do` block is another way to write it. -/
def rootThenTwelveOver (n : Nat) : Option Nat := do
  let r ← root n
  twelveOver r
-- #endregion

-- #region partial
/-- The same objects once more, for functions that may have no answer. -/
def Partial : Type 1 := Type

/-- And for relations. -/
def Rel : Type 1 := Type
-- #endregion

-- #region recipe
/-- What we used about each embellishment `M`, and nothing more. -/
structure Recipe (M : Type → Type) where
  /-- embellish a plain value, adding nothing -/
  plain : {A : Type} → A → M A
  /-- open an embellished value, run the next function, combine the embellishments -/
  andThen : {A B : Type} → M A → (A → M B) → M B
  plain_andThen : ∀ {A B : Type} (a : A) (f : A → M B), andThen (plain a) f = f a
  andThen_plain : ∀ {A : Type} (m : M A), andThen m plain = m
  andThen_assoc : ∀ {A B C : Type} (m : M A) (f : A → M B) (g : B → M C),
    andThen (andThen m f) g = andThen m (fun a => andThen (f a) g)

def Kleisli {M : Type → Type} (_R : Recipe M) : Type 1 := Type
-- #endregion

end Cats.I.L3_2
