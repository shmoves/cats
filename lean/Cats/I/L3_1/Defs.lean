/-
Lecture 3.1: Examples of categories, orders, monoids. Definitions used by the exercises.
-/
import Cats.Category
import Cats.I.L2_1.Defs
namespace Cats.I.L3_1
open Cats
-- One type can carry several category structures here, so they are plain `def`s, not `instance`s.
set_option warn.classDefReducibility false

universe u v

/-! ## The smallest categories -/

-- #region small
/-- No objects. `Empty` is the type without values, so there is nothing to define:
`nofun` says "this function has no cases". -/
def zero : Category Empty where
  Hom     := nofun
  id      := nofun
  comp {A} := nomatch A
  id_comp {A} := nomatch A
  comp_id {A} := nomatch A
  assoc {A} := nomatch A

/-- One object and one arrow. `Unit` is the type with exactly one value, written `()`. -/
def one : Category Unit where
  Hom _ _  := Unit
  id _     := ()
  comp _ _ := ()
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl
-- #endregion

/-! ## Graphs and paths -/

-- #region graph
/-- A directed graph. Between two nodes there may be no edge, one edge, or many. -/
structure Graph where
  Node : Type
  Edge : Node → Node → Type
-- #endregion

-- #region path
/-- `Path G a b` is the type of routes from `a` to `b` along the edges of `G`. -/
inductive Path (G : Graph) : G.Node → G.Node → Type where
  /-- The empty path: stay at `a`. -/
  | stay (a : G.Node) : Path G a a
  /-- First walk `p`, then take one more edge `e`. -/
  | step {a b c : G.Node} (e : G.Edge b c) (p : Path G a b) : Path G a c
-- #endregion

-- #region path-comp
/-- `comp q p` walks `p` first and `q` afterwards. -/
def Path.comp {G : Graph} {a b c : G.Node} : Path G b c → Path G a b → Path G a c
  | .stay _,   p => p
  | .step e q, p => .step e (q.comp p)

/-- The number of edges in a path. -/
def Path.length {G : Graph} {a b : G.Node} : Path G a b → Nat
  | .stay _   => 0
  | .step _ q => q.length + 1
-- #endregion

/-! ## Orders -/

-- #region orders
structure IsPreorder {A : Type} (R : A → A → Prop) : Prop where
  refl  : ∀ a, R a a
  trans : ∀ {a b c}, R a b → R b c → R a c

structure IsPartialOrder {A : Type} (R : A → A → Prop) : Prop extends IsPreorder R where
  antisymm : ∀ {a b}, R a b → R b a → a = b

structure IsTotalOrder {A : Type} (R : A → A → Prop) : Prop extends IsPartialOrder R where
  total : ∀ a b, R a b ∨ R b a
-- #endregion

-- #region preorder-category
/-- Every preorder is a category. An arrow `a ⟶ b` is a boxed proof of `R a b`. -/
def preorderCategory {A : Type} {R : A → A → Prop} (h : IsPreorder R) : Category A where
  Hom a b  := PLift (R a b)
  id a     := ⟨h.refl a⟩
  comp g f := ⟨h.trans f.down g.down⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl
-- #endregion

-- #region thin
/-- Thin: any two arrows with the same source and the same target are equal. -/
def Thin (Obj : Type u) [Category.{u, v} Obj] : Prop :=
  ∀ (A B : Obj) (f g : A ⟶ B), f = g
-- #endregion

-- #region preorder-thin
theorem preorder_thin {A : Type} {R : A → A → Prop} (h : IsPreorder R) :
    @Thin A (preorderCategory h) := by
  intro a b f g
  obtain ⟨p⟩ := f    -- p and q are proofs of the same statement `R a b`,
  obtain ⟨q⟩ := g    -- so Lean treats them as equal
  rfl
-- #endregion

-- #region relevance
/-- Two proofs of the same statement are always equal, by definition. -/
example (P : Prop) (p q : P) : p = q := rfl

/-- Two values of the same type need not be: here are two different functions `Bool → Bool`. -/
example : (fun b : Bool => b) ≠ (fun b : Bool => !b) :=
  fun h => nomatch congrFun h true
-- #endregion

-- #region related
/-- Forget which arrows there are, and keep only whether there is one.
`Nonempty T` is the statement "the type `T` has at least one value". -/
def Related {Obj : Type u} [Category.{u, v} Obj] (A B : Obj) : Prop :=
  Nonempty (A ⟶ B)
-- #endregion

/-! ## Monoids -/

-- #region monoid
/-- A monoid in the language of sets: elements, an operation, a unit, and laws. -/
structure Monoid where
  Carrier : Type
  mul : Carrier → Carrier → Carrier
  one : Carrier
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
-- #endregion

-- #region monoid-examples
def natAdd : Monoid where
  Carrier := Nat
  mul a b := a + b
  one := 0
  one_mul := Nat.zero_add
  mul_one := Nat.add_zero
  mul_assoc := Nat.add_assoc

/-- Lists over any type `T`. With `T := Char` these are strings. -/
def lists (T : Type) : Monoid where
  Carrier := List T
  mul a b := a ++ b
  one := []
  one_mul := List.nil_append
  mul_one := List.append_nil
  mul_assoc := List.append_assoc
-- #endregion

-- #region monoid-category
/-- A monoid in the language of categories. The only object is `()`, which carries
no information. The elements of the monoid are the arrows. -/
def Monoid.toCategory (M : Monoid) : Category Unit where
  Hom _ _  := M.Carrier
  id _     := M.one
  comp g f := M.mul g f
  id_comp  := M.one_mul
  comp_id  := M.mul_one
  assoc    := M.mul_assoc
-- #endregion

-- #region act
/-- "Multiply by `m` on the left", an honest function. In `natAdd`, `act 5` is "add five". -/
def Monoid.act (M : Monoid) (m : M.Carrier) : M.Carrier → M.Carrier :=
  fun x => M.mul m x
-- #endregion

end Cats.I.L3_1
