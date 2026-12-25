/-
Lecture 2.2: Monomorphisms, simple types. Definitions used by the exercises.
`Injective`, `Surjective`, `IsIso`, `Epi` and `Mono` come from Lecture 2.1.
-/
import Cats.I.L2_1.Defs
namespace Cats.I.L2_2
open Cats
open Cats.I.L2_1 (Injective Surjective IsIso Epi Mono)

universe u v

/-! ## Monomorphisms -/

-- #region mono
/-- `Mono f`, written out: `f` can be cancelled on the left.
`Iff.rfl` means that Lean sees no difference between the two sides. -/
theorem mono_def {Obj : Type u} [Category.{u, v} Obj] {A B : Obj} (f : A ⟶ B) :
    Mono f ↔ ∀ (C : Obj) (h₁ h₂ : C ⟶ A), f ⊚ h₁ = f ⊚ h₂ → h₁ = h₂ :=
  Iff.rfl
-- #endregion

/-! ## The simplest types -/

-- #region simple-types
/-- No constructors, so there is no way to build a value. -/
inductive Void : Type

/-- One constructor, so exactly one value. -/
inductive One : Type where
  | star

/-- Three constructors, so exactly three values. -/
inductive Color : Type where
  | red | green | blue
-- #endregion

-- #region from-empty
/-- One answer for each possible case, and there are no cases.
The braces around `A` mean: Lean works out from the context which type `A` is. -/
def fromEmpty {A : Type} : Empty → A := fun v => nomatch v

/-- The identity on `Empty`. The category laws demand that it exists. -/
def idEmpty : Empty → Empty := fun v => v
-- #endregion

-- #region to-unit
/-- Ignore the input, answer `()`. The underscore means "I will not use this input". -/
def toUnit {A : Type} : A → Unit := fun _ => ()

/-- Every other function into `Unit` is the same function. -/
theorem toUnit_unique {A : Type} (f : A → Unit) : f = toUnit := rfl
-- #endregion

-- #region points
/-- From an element to a function... -/
def point {A : Type} (a : A) : Unit → A := fun _ => a

/-- ...and back: call the function. -/
def value {A : Type} (p : Unit → A) : A := p ()

theorem value_point {A : Type} (a : A) : value (point a) = a := rfl
theorem point_value {A : Type} (p : Unit → A) : point (value p) = p := rfl

/-- Applying `f` to the element is composing `f` with the arrow. -/
theorem apply_is_comp {A B : Type} (f : A → B) (a : A) :
    f ∘ point a = point (f a) := rfl
-- #endregion

/-! ## Statements as types -/

-- #region div4
/-- "If `n` is a multiple of 4, then `n` is even", proved by writing a function.
Input: a `k` and a proof of `n = 4 * k`. Output: `2 * k` and a proof of `n = 2 * (2 * k)`.
(`omega` is a tactic that does simple integer arithmetic.) -/
theorem even_of_div4 (n : Nat) : (∃ k, n = 4 * k) → (∃ m, n = 2 * m) :=
  fun ⟨k, hk⟩ => ⟨2 * k, by omega⟩
-- #endregion

-- #region from-false
/-- The same definition as `fromEmpty`, one line up in the world of statements. -/
theorem from_false (P : Prop) : False → P := fun h => nomatch h

/-- `True` has one proof, and it needs no input. -/
theorem to_true (P : Prop) : P → True := fun _ => trivial
-- #endregion

-- #region prop-vs-type
/-- `False` and `Empty`: each gives the other, because neither ever has a value. -/
def falseToEmpty : False → Empty := fun h => nomatch h
theorem emptyToFalse : Empty → False := fun v => nomatch v

/-- Any two proofs of one statement count as equal... -/
theorem proofs_equal (P : Prop) (p q : P) : p = q := rfl

/-- ...but two values of a data type may differ. -/
theorem bools_differ : true ≠ false := nofun
-- #endregion

-- #region predicates
/-- A predicate you can run: it computes `true` or `false`. -/
def isDigit (c : Char) : Bool := '0' ≤ c && c ≤ '9'

/-- A predicate you can state: for each `n` it gives a statement, not an answer. -/
def IsSquare (n : Nat) : Prop := ∃ k, k * k = n
-- #endregion

-- #region even
def evenBool (n : Nat) : Bool := n % 2 == 0
def EvenProp (n : Nat) : Prop := ∃ k, n = 2 * k
-- #endregion

end Cats.I.L2_2
