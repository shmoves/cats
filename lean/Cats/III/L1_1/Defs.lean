/-
Lecture III 1.1: Overview part 1. Expressions with variables: evaluating, substituting, laws.
-/
import Cats.II.L3_2.Defs
import Cats.II.L8_1.Defs
import Cats.I.L10_1.Defs
namespace Cats.III.L1_1
open Cats
open Cats.II.L3_2 (Mon lists natAdd natMul)
open Cats.II.L8_1 (MonF monF plus minus IsMonoid)
open Cats.I.L10_1 (BindMonad)

/-! ## A theorem from three axioms, and a trick -/

-- #region unit-unique
/-- A theorem about all monoids: whatever behaves like a unit on the left *is* the unit. -/
theorem unit_unique (M : Mon) (u : M.Carrier) (h : ∀ a, M.mul u a = a) : u = M.one :=
  calc u
    _ = M.mul u M.one := (M.mul_one u).symm      -- an axiom: the unit law on the right
    _ = M.one := h M.one                         -- the assumption about u
-- #endregion

-- #region lawvere
/-- Lawvere's fixed-point theorem, for sets. If the rows of a table contain *every* function
`A → B`, then every `t : B → B` leaves some element where it is. -/
theorem fixed_point {A B : Type} (e : A → (A → B)) (all : ∀ g : A → B, ∃ a, e a = g)
    (t : B → B) : ∃ b, t b = b := by
  obtain ⟨c, hc⟩ := all (fun a => t (e a a))     -- the changed diagonal is some row c
  refine ⟨e c c, ?_⟩                             -- look at the place where row c meets the diagonal
  exact (congrFun hc c).symm                     -- hc at c says: e c c = t (e c c)
-- #endregion

-- #region cantor-again
/-- Cantor: `not` moves both booleans, so no table contains every function `A → Bool`. -/
theorem cantor_again {A : Type} (e : A → (A → Bool)) : ¬ ∀ g, ∃ a, e a = g := by
  intro all
  obtain ⟨b, hb⟩ := fixed_point e all not
  cases b <;> cases hb
-- #endregion

/-! ## One claim, three forms -/

-- #region square
/-- The program: compute both sides. The equation: the statement for *all* numbers. -/
def bigSquare (a b : Nat) : Nat := (a + b) * (a + b)
def fourPieces (a b : Nat) : Nat := a * a + a * b + a * b + b * b

#guard bigSquare 3 2 == 25
#guard fourPieces 3 2 == 25

theorem same_area (a b : Nat) : bigSquare a b = fourPieces a b := by
  show (a + b) * (a + b) = _
  rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm b a, ← Nat.add_assoc]
  rfl
-- #endregion

-- #region distance
/-- The square of the distance between two points. The number of dimensions is the length
of the lists, and nothing in the program asks how long they are. -/
def dist2 : List Int → List Int → Int
  | x :: xs, y :: ys => (x - y) * (x - y) + dist2 xs ys
  | _, _ => 0

#guard dist2 [0, 0] [3, 4] == 25                      -- the plane: distance 5
#guard dist2 [0, 0, 0] [1, 2, 2] == 9                 -- space: distance 3
#guard dist2 [0, 0, 0, 0] [1, 1, 1, 1] == 4           -- four dimensions: distance 2
-- #endregion

/-! ## Expressions with variables -/

-- #region term
/-- An expression: a variable, the unit, or a product of two expressions.
`X` is the type of the variables. -/
inductive Term (X : Type) where
  | var (x : X)
  | unit
  | mul (l r : Term X)
  deriving DecidableEq, Repr
-- #endregion

open Term

-- #region term-examples
/-- x · (y · e), with characters as variables. -/
def sample : Term Char := mul (var 'x') (mul (var 'y') unit)
-- #endregion

-- #region eval
/-- Evaluate an expression. `A` says what the unit and the product mean (an algebra, II 8.1),
and `env` says what the variables stand for. -/
def eval {X : Type} (A : Algebra monF) (env : X → A.carrier) : Term X → A.carrier
  | var x   => env x
  | unit    => A.act MonF.unit
  | mul l r => A.act (MonF.mul (eval A env l) (eval A env r))
-- #endregion

-- #region ops
/-- Every monoid gives an algebra: keep the unit and the operation, forget the laws. -/
abbrev ops (M : Mon) : Algebra monF where
  carrier := M.Carrier
  act
    | .unit    => M.one
    | .mul x y => M.mul x y
-- #endregion

-- #region eval-examples
def values : Char → Nat
  | 'x' => 3
  | 'y' => 5
  | _   => 0

example : eval (ops natAdd) values sample = 3 + (5 + 0) := rfl
example : eval (ops natMul) values sample = 3 * (5 * 1) := rfl
example : eval (ops (lists Char)) (fun c => [c, c]) sample = ['x', 'x', 'y', 'y'] := rfl
-- #endregion

/-! ## Substitution -/

-- #region subst
/-- Substitution: replace every variable `x` by the expression `σ x`, and leave the rest alone. -/
def subst {X Y : Type} : Term X → (X → Term Y) → Term Y
  | var x,   σ => σ x
  | unit,    _ => unit
  | mul l r, σ => mul (subst l σ) (subst r σ)
-- #endregion

-- #region subst-example
/-- x becomes u · v, and y becomes x. -/
def swapIn : Char → Term Char
  | 'x' => mul (var 'u') (var 'v')
  | 'y' => var 'x'
  | c   => var c

example : subst sample swapIn = mul (mul (var 'u') (var 'v')) (mul (var 'x') unit) := rfl
-- #endregion

-- #region subst-steps
example :
    subst (mul (var 'x') (mul (var 'y') unit)) swapIn
      = mul (subst (var 'x') swapIn) (subst (mul (var 'y') unit) swapIn) := rfl
example :
    subst (mul (var 'y') unit) swapIn
      = mul (subst (var 'y') swapIn) (subst unit swapIn) := rfl
example : subst (var 'x') swapIn = mul (var 'u') (var 'v') := rfl      -- a leaf: look it up
example : subst (var 'y') swapIn = var 'x' := rfl
example : subst unit swapIn = unit := rfl                              -- no variable: no change
-- #endregion

-- #region term-monad
/-- `var` and `subst` are `return` and `bind` of a monad (the second presentation of I 10.1). -/
def termMonad : BindMonad Term where
  ret  := var
  bind := subst
  ret_bind _ _ := rfl
  bind_ret t := by
    induction t with
    | var x => rfl
    | unit => rfl
    | mul l r hl hr => show mul (subst l var) (subst r var) = mul l r; rw [hl, hr]
  bind_assoc t σ τ := by
    induction t with
    | var x => rfl
    | unit => rfl
    | mul l r hl hr =>
      show mul (subst (subst l σ) τ) (subst (subst r σ) τ) = _
      rw [hl, hr]
      rfl
-- #endregion

-- #region build
/-- Expressions are an algebra as well. "Evaluating" a layer means: write it down. -/
abbrev terms (Y : Type) : Algebra monF where
  carrier := Term Y
  act
    | .unit    => unit
    | .mul l r => mul l r

/-- Substituting is evaluating, with expressions as the answers. -/
theorem subst_is_eval {X Y : Type} (t : Term X) (σ : X → Term Y) :
    subst t σ = eval (terms Y) σ t := by
  induction t with
  | var x => rfl
  | unit => rfl
  | mul l r hl hr => show mul (subst l σ) (subst r σ) = _; rw [hl, hr]; rfl
-- #endregion

-- #region eval-subst
/-- Build and then evaluate, or evaluate the parts first and use the answers as values. -/
theorem eval_subst {X Y : Type} (A : Algebra monF) (env : Y → A.carrier)
    (t : Term X) (σ : X → Term Y) :
    eval A env (subst t σ) = eval A (fun x => eval A env (σ x)) t := by
  induction t with
  | var x => rfl
  | unit => rfl
  | mul l r hl hr =>
    show A.act (.mul (eval A env (subst l σ)) (eval A env (subst r σ))) = _
    rw [hl, hr]
    rfl
-- #endregion

-- #region evaluator
/-- Elements of the carrier as variables: each stands for itself. -/
def run (A : Algebra monF) : Term A.carrier → A.carrier := eval A (fun a => a)

def flattenTerm {X : Type} (tt : Term (Term X)) : Term X := subst tt (fun t => t)
def mapTerm {X Y : Type} (f : X → Y) (t : Term X) : Term Y := subst t (fun x => var (f x))

/-- First law: an expression that is only the element `a` has the value `a`. -/
theorem run_var (A : Algebra monF) (a : A.carrier) : run A (var a) = a := rfl

/-- Second law: remove the inner brackets and evaluate, or evaluate inside them first. -/
theorem run_flatten (A : Algebra monF) (tt : Term (Term A.carrier)) :
    run A (flattenTerm tt) = run A (mapTerm (run A) tt) := by
  show eval A (fun a => a) (subst tt _) = eval A (fun a => a) (subst tt _)
  rw [eval_subst, eval_subst]
  rfl
-- #endregion

/-! ## Laws -/

-- #region holds
/-- An equation between two expressions *holds* in `A` if both sides have the same value,
whatever the variables stand for. -/
def Holds {X : Type} (A : Algebra monF) (s t : Term X) : Prop :=
  ∀ env : X → A.carrier, eval A env s = eval A env t

def assocLeft  : Term Char := mul (mul (var 'x') (var 'y')) (var 'z')
def assocRight : Term Char := mul (var 'x') (mul (var 'y') (var 'z'))

theorem plus_assoc : Holds plus assocLeft assocRight :=
  fun env => Int.add_assoc (env 'x') (env 'y') (env 'z')

theorem minus_not_assoc : ¬ Holds minus assocLeft assocRight := by
  intro h
  have e : (5 - 3) - 1 = 5 - (3 - 1 : Int) :=
    h (fun c => if c = 'x' then 5 else if c = 'y' then 3 else 1)
  exact absurd e (by decide)
-- #endregion

-- #region float
-- On paper both sums are 0.6. In floating-point arithmetic the brackets matter.
#guard (0.1 + 0.2) + 0.3 != (0.1 + (0.2 + 0.3) : Float)
#guard (1e16 + 1.0) + 1.0 != (1e16 + (1.0 + 1.0) : Float)
-- #endregion

-- #region forced
/-- `Forced s t`: the monoid laws turn `s` into `t`. There are the three laws, the rules that
every equality obeys, and the rule that you may work inside a product. Nothing else. -/
inductive Forced {X : Type} : Term X → Term X → Prop where
  | unitLeft  (t : Term X)     : Forced (mul unit t) t
  | unitRight (t : Term X)     : Forced (mul t unit) t
  | assoc     (r s t : Term X) : Forced (mul (mul r s) t) (mul r (mul s t))
  | refl      (t : Term X)     : Forced t t
  | symm      {s t : Term X}   : Forced s t → Forced t s
  | trans     {r s t : Term X} : Forced r s → Forced s t → Forced r t
  | inside    {s s' t t' : Term X} : Forced s s' → Forced t t' → Forced (mul s t) (mul s' t')
-- #endregion

-- #region forced-holds
/-- What the laws force is true in every monoid. -/
theorem Forced.holds {X : Type} {s t : Term X} (h : Forced s t) (M : Mon) : Holds (ops M) s t := by
  intro env
  induction h with
  | unitLeft t => exact M.one_mul _
  | unitRight t => exact M.mul_one _
  | assoc r s t => exact M.mul_assoc _ _ _
  | refl t => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | inside _ _ ih₁ ih₂ => show M.mul _ _ = M.mul _ _; rw [ih₁, ih₂]
-- #endregion

/-! ## Lists -/

-- #region letters
/-- Read the variables from left to right. Units and brackets leave no trace. -/
def letters {X : Type} : Term X → List X
  | var x   => [x]
  | unit    => []
  | mul l r => letters l ++ letters r

example : letters sample = ['x', 'y'] := rfl
example : letters assocLeft = letters assocRight := rfl

/-- It is one more evaluation: in the monoid of lists, where `x` stands for `[x]`. -/
theorem letters_is_eval {X : Type} (t : Term X) :
    letters t = eval (ops (lists X)) (fun x => [x]) t := by
  induction t with
  | var x => rfl
  | unit => rfl
  | mul l r hl hr => show letters l ++ letters r = _; rw [hl, hr]; rfl
-- #endregion

-- #region tidy
/-- One chosen expression for each list: brackets to the right, one unit at the end. -/
def tidy {X : Type} : List X → Term X
  | []      => unit
  | x :: xs => mul (var x) (tidy xs)

theorem tidy_append {X : Type} (xs ys : List X) :
    Forced (mul (tidy xs) (tidy ys)) (tidy (xs ++ ys)) := by
  induction xs with
  | nil => exact .unitLeft _
  | cons x xs ih => exact .trans (.assoc _ _ _) (.inside (.refl _) ih)

/-- With the laws alone, every expression can be brought into this shape. -/
theorem forced_tidy {X : Type} (t : Term X) : Forced t (tidy (letters t)) := by
  induction t with
  | var x => exact .symm (.unitRight _)
  | unit => exact .refl _
  | mul l r hl hr => exact .trans (.inside hl hr) (tidy_append _ _)
-- #endregion

-- #region same-letters
/-- The laws make two expressions equal exactly when they contain the same list of variables. -/
theorem forced_iff {X : Type} (s t : Term X) : Forced s t ↔ letters s = letters t := by
  constructor
  · intro h
    rw [letters_is_eval, letters_is_eval]
    exact h.holds (lists X) (fun x => [x])       -- lists are a monoid
  · intro h
    have ht := forced_tidy t
    rw [← h] at ht                               -- both have the same tidy form
    exact .trans (forced_tidy s) (.symm ht)
-- #endregion

-- #region complete
/-- An equation that is true in *all* monoids can be derived from the three laws. -/
theorem forced_iff_all {X : Type} (s t : Term X) :
    Forced s t ↔ ∀ M : Mon, Holds (ops M) s t := by
  constructor
  · intro h M
    exact h.holds M
  · intro h
    apply (forced_iff s t).mpr
    rw [letters_is_eval, letters_is_eval]
    exact h (lists X) (fun x => [x])
-- #endregion

/-! ## The three descriptions of one operation -/

-- #region meaning
/-- Two variables, called 0 and 1. An expression in them is an operation with two inputs,
in every algebra at once. -/
def meaning (A : Algebra monF) (t : Term Nat) (a b : A.carrier) : A.carrier :=
  eval A (fun i => if i = 0 then a else b) t

def product  : Term Nat := mul (var 0) (var 1)
def opposite : Term Nat := mul (var 1) (var 0)
def doubled  : Term Nat := mul (var 0) (var 0)

example : meaning (ops natAdd) product  = fun (a b : Nat) => a + b := rfl
example : meaning (ops natMul) product  = fun (a b : Nat) => a * b := rfl
example : meaning (ops (lists Char)) product  = fun (a b : List Char) => a ++ b := rfl
example : meaning (ops (lists Char)) opposite = fun (a b : List Char) => b ++ a := rfl
example : meaning (ops natMul) doubled  = fun (a _ : Nat) => a * a := rfl

/-- In `(ℕ, +)` the expressions x · y and y · x have the same meaning. Among lists they have not. -/
theorem collapsed : meaning (ops natAdd) product = meaning (ops natAdd) opposite := by
  funext (a : Nat) (b : Nat)
  exact Nat.add_comm a b

theorem not_collapsed : meaning (ops (lists Char)) product ≠ meaning (ops (lists Char)) opposite :=
  fun h => absurd (congrFun (congrFun h ['a']) ['b']) (by decide : ¬ (['a', 'b'] = ['b', 'a']))
-- #endregion

/-! ## One claim about expressions, for the diagrams -/

-- #region rename
/-- Rename and read, or read and rename: the same list. -/
theorem letters_rename {X Y : Type} (f : X → Y) (t : Term X) :
    letters (mapTerm f t) = (letters t).map f := by
  induction t with
  | var x => rfl
  | unit => rfl
  | mul l r hl hr =>
    show letters (mapTerm f l) ++ letters (mapTerm f r) = (letters l ++ letters r).map f
    rw [hl, hr, List.map_append]

#guard letters (mapTerm Char.toUpper sample) == ['X', 'Y']
#guard (letters sample).map Char.toUpper == ['X', 'Y']
-- #endregion

end Cats.III.L1_1
