/-
Lecture II 8.1: F-algebras and Lambek's lemma. Definitions used by the chapter and the exercises.
-/
import Cats.Algebra
import Cats.I.L2_1.Defs
namespace Cats.II.L8_1
open Cats Cats.I.L2_1

universe u v

/-! ## One layer of an expression -/

-- #region expr
/-- A whole expression: the holes of a layer are filled with expressions again. -/
inductive Expr where
  | num (n : Nat)
  | add (l r : Expr)
  | mul (l r : Expr)
-- #endregion

-- #region layer
/-- One layer of an expression. `X` is the type of whatever stands in the holes. -/
inductive ExprF (X : Type) where
  | num (n : Nat)
  | add (l r : X)
  | mul (l r : X)
-- #endregion

-- #region layer-examples
example : ExprF Nat           := .add 2 3
example : ExprF String        := .add "2" "(5 * x)"
example : ExprF (ExprF Nat)   := .mul (.add 2 3) (.num 4)
example : ExprF Empty         := .num 7       -- without fillings, only `num` is possible
example : Expr                := .mul (.add (.num 2) (.num 3)) (.num 4)
-- #endregion

-- #region layer-functor
/-- Apply `f` in the holes. The number in `num n` is no hole, so it stays. -/
def exprF : Functor Type Type where
  obj := ExprF
  map f
    | .num n   => .num n
    | .add l r => .add (f l) (f r)
    | .mul l r => .mul (f l) (f r)
  map_id _     := by funext e; cases e <;> rfl
  map_comp _ _ := by funext e; cases e <;> rfl
-- #endregion

/-! ## Algebras: one functor, many evaluations -/

-- #region value
/-- What is a layer worth, if the numbers in its holes are the values of the parts? -/
def valueOf : ExprF Nat → Nat
  | .num n   => n
  | .add l r => l + r
  | .mul l r => l * r

/-- The carrier `Nat` and the function `valueOf`, packed up as an algebra of `exprF`. -/
abbrev value : Algebra exprF := ⟨Nat, valueOf⟩
-- #endregion

-- #region more-algebras
/-- How is it written? -/
def textOf : ExprF String → String
  | .num n   => toString n
  | .add l r => "(" ++ l ++ " + " ++ r ++ ")"
  | .mul l r => "(" ++ l ++ " * " ++ r ++ ")"

/-- How many layers does it have? -/
def depthOf : ExprF Nat → Nat
  | .num _   => 1
  | .add l r => max l r + 1
  | .mul l r => max l r + 1

/-- What is the last decimal digit of the value? -/
def digitOf : ExprF Nat → Nat
  | .num n   => n % 10
  | .add l r => (l + r) % 10
  | .mul l r => (l * r) % 10

abbrev text      : Algebra exprF := ⟨String, textOf⟩
abbrev depth     : Algebra exprF := ⟨Nat, depthOf⟩     -- the carrier of `value`, another algebra
abbrev lastDigit : Algebra exprF := ⟨Nat, digitOf⟩
-- #endregion

-- #region evaluate-layer
example : valueOf (.mul 5 4) = 20 := rfl
example : textOf (.mul "(2 + 3)" "4") = "((2 + 3) * 4)" := rfl
example : depthOf (.mul 2 1) = 3 := rfl
example : digitOf (.mul 5 4) = 0 := rfl
-- #endregion

-- #region bottom-up
/-- Two layers, from the inside out: first in the holes, then the layer that is left. -/
example : valueOf (exprF.map valueOf (.mul (.add 2 3) (.num 4))) = 20 := rfl
-- #endregion

/-! ## The operations of a monoid, without the laws -/

-- #region monoid-functor
/-- The operations of a monoid: one constant, and one operation with two arguments. -/
inductive MonF (X : Type) where
  | unit
  | mul (x y : X)

def monF : Functor Type Type where
  obj := MonF
  map f
    | .unit    => .unit
    | .mul x y => .mul (f x) (f y)
  map_id _     := by funext e; cases e <;> rfl
  map_comp _ _ := by funext e; cases e <;> rfl
-- #endregion

-- #region monoid-algebras
def plusOf : MonF Int → Int
  | .unit    => 0
  | .mul x y => x + y

/-- The same functor accepts subtraction, although this is no monoid. -/
def minusOf : MonF Int → Int
  | .unit    => 0
  | .mul x y => x - y

abbrev plus  : Algebra monF := ⟨Int, plusOf⟩
abbrev minus : Algebra monF := ⟨Int, minusOf⟩
-- #endregion

-- #region laws
/-- What a monoid demands on top of being an algebra. -/
structure IsMonoid (A : Algebra monF) : Prop where
  unit_mul  : ∀ x, A.act (.mul (A.act .unit) x) = x
  mul_unit  : ∀ x, A.act (.mul x (A.act .unit)) = x
  mul_assoc : ∀ x y z, A.act (.mul (A.act (.mul x y)) z) = A.act (.mul x (A.act (.mul y z)))

theorem plus_monoid : IsMonoid plus where
  unit_mul  := Int.zero_add
  mul_unit  := Int.add_zero
  mul_assoc := Int.add_assoc

theorem minus_not_monoid : ¬ IsMonoid minus := by
  intro h
  have e : (5 - 3) - 1 = 5 - (3 - 1 : Int) := h.mul_assoc 5 3 1
  exact absurd e (by decide)               -- 1 is not 3
-- #endregion

/-! ## Homomorphisms -/

-- #region last-digit-hom
/-- "Take the last digit" is an arrow of algebras from `value` to `lastDigit`. -/
def takeDigit : value ⟶ lastDigit where
  arrow := fun n => n % 10
  comm := by
    funext e
    cases e with
    | num n   => rfl                    -- n % 10 on both paths
    | add l r => exact Nat.add_mod l r 10   -- (l + r) % 10 = (l % 10 + r % 10) % 10
    | mul l r => exact Nat.mul_mod l r 10
-- #endregion

-- #region double-no-hom
/-- Doubling is not an arrow of algebras from `value` to itself. -/
theorem double_no_hom : ¬ ∃ h : value ⟶ value, h.arrow = fun (n : Nat) => 2 * n := by
  intro ⟨h, e⟩
  have c := congrFun h.comm (.num 1)    -- both paths, starting at the layer `num 1`
  rw [e] at c
  exact absurd c (by decide : ¬ (2 * 1 = 1))
-- #endregion

/-! ## Initial algebras -/

-- #region initial
/-- `I` is initial: exactly one arrow from `I` to every object (Lecture I 4.1). -/
structure IsInitial {Obj : Type u} [Category.{u, v} Obj] (I : Obj) : Prop where
  exist  : ∀ X : Obj, Nonempty (I ⟶ X)
  unique : ∀ (X : Obj) (f g : I ⟶ X), f = g
-- #endregion

-- #region expr-algebra
/-- Expressions as an algebra. "Evaluating" a layer means: put it on top. -/
def build : ExprF Expr → Expr
  | .num n   => .num n
  | .add l r => .add l r
  | .mul l r => .mul l r

abbrev syn : Algebra exprF := ⟨Expr, build⟩
-- #endregion

-- #region eval
/-- Evaluate a whole expression with the algebra `A`. -/
def evalWith (A : Algebra exprF) : Expr → A.carrier
  | .num n   => A.act (.num n)
  | .add l r => A.act (.add (evalWith A l) (evalWith A r))
  | .mul l r => A.act (.mul (evalWith A l) (evalWith A r))
-- #endregion

-- #region expr-initial
theorem expr_initial : IsInitial syn where
  exist A := ⟨{ arrow := evalWith A, comm := by funext e; cases e <;> rfl }⟩
  unique A f g := by
    apply Algebra.Hom.ext
    funext (e : Expr)
    induction e with
    | num n => exact (congrFun f.comm (.num n)).trans (congrFun g.comm (.num n)).symm
    | add l r hl hr =>
      calc f.arrow (.add l r)
        _ = A.act (.add (f.arrow l) (f.arrow r)) := congrFun f.comm (.add l r)
        _ = A.act (.add (g.arrow l) (g.arrow r)) := by rw [hl, hr]
        _ = g.arrow (.add l r) := (congrFun g.comm (.add l r)).symm
    | mul l r hl hr =>
      calc f.arrow (.mul l r)
        _ = A.act (.mul (f.arrow l) (f.arrow r)) := congrFun f.comm (.mul l r)
        _ = A.act (.mul (g.arrow l) (g.arrow r)) := by rw [hl, hr]
        _ = g.arrow (.mul l r) := (congrFun g.comm (.mul l r)).symm
-- #endregion

-- #region eval-hom
def evalHom (A : Algebra exprF) : syn ⟶ A :=
  { arrow := evalWith A, comm := by funext e; cases e <;> rfl }
-- #endregion

-- #region digit-theorem
/-- Compute with all digits and cut at the end, or cut after every step: the same digit. -/
theorem digit_early_or_late (e : Expr) :
    evalWith value e % 10 = evalWith lastDigit e := by
  have same : takeDigit ⊚ evalHom value = evalHom lastDigit :=
    expr_initial.unique lastDigit _ _        -- two arrows out of an initial object
  exact congrFun (congrArg Algebra.Hom.arrow same) e
-- #endregion

/-! ## Lambek's lemma -/

section
variable {C : Type u} [Category.{u, v} C] {F : Functor C C}

-- #region next
/-- One more layer: from an algebra on `I` make one on `F I`, by working inside the outer layer. -/
abbrev next (I : Algebra F) : Algebra F where
  carrier := F.obj I.carrier
  act     := F.map I.act
-- #endregion

-- #region act-hom
/-- The structure map itself is an arrow of algebras. Both paths of its square are the same path. -/
def actHom (I : Algebra F) : next I ⟶ I where
  arrow := I.act
  comm  := rfl
-- #endregion

-- #region lambek
/-- Lambek's lemma: the structure map of an initial algebra is an isomorphism. -/
theorem lambek {I : Algebra F} (h : IsInitial I) : IsIso I.act := by
  obtain ⟨m⟩ := h.exist (next I)                                -- step 2
  let u : I.carrier ⟶ F.obj I.carrier := m.arrow
  have round : actHom I ⊚ m = 𝟙 I := h.unique I _ _             -- steps 3 and 4
  have au : I.act ⊚ u = 𝟙 I.carrier :=
    congrArg Algebra.Hom.arrow round
  have square : u ⊚ I.act = F.map I.act ⊚ F.map u := m.comm
  refine ⟨u, ?_, au⟩
  calc u ⊚ I.act                                                -- step 5
    _ = F.map I.act ⊚ F.map u := square
    _ = F.map (I.act ⊚ u) := (F.map_comp _ _).symm
    _ = F.map (𝟙 I.carrier) := by rw [au]
    _ = 𝟙 (F.obj I.carrier) := F.map_id _
-- #endregion
end

-- #region peel
/-- What the inverse does for expressions: take the top layer off. -/
def peel : Expr → ExprF Expr
  | .num n   => .num n
  | .add l r => .add l r
  | .mul l r => .mul l r

example : (fun e => build (peel e)) = fun e => e := by funext e; cases e <;> rfl
example : (fun x => peel (build x)) = fun x => x := by funext x; cases x <;> rfl
-- #endregion

/-! ## The power set functor -/

-- #region power
/-- Subsets, written as questions: `S x` means "x is in S".
A function `f` sends `S` to the set of all values `f x` with `x` in `S`. -/
def power : Functor Type Type where
  obj X := X → Prop
  map f := fun S y => ∃ x, S x ∧ f x = y
  map_id _ := by
    funext S y
    exact propext ⟨fun ⟨_, s, e⟩ => e ▸ s, fun s => ⟨y, s, rfl⟩⟩
  map_comp g f := by
    funext S z
    exact propext ⟨fun ⟨x, s, e⟩ => ⟨f x, ⟨x, s, rfl⟩, e⟩,
      fun ⟨_, ⟨x, s, e₁⟩, e₂⟩ => ⟨x, s, by rw [← e₂, ← e₁]; rfl⟩⟩
-- #endregion

-- #region cantor
/-- Cantor: no function from `X` reaches every subset of `X`. -/
theorem cantor {X : Type} (e : X → (X → Prop)) : ¬ ∀ S, ∃ x, e x = S := by
  intro surj
  obtain ⟨d, hd⟩ := surj (fun x => ¬ e x x)     -- the elements that are not in their own set
  have h : e d d = ¬ e d d := congrFun hd d
  have no : ¬ e d d := fun y => (h ▸ y : ¬ e d d) y
  exact no (h ▸ no)
-- #endregion

-- #region power-no-initial
/-- The power set functor has no initial algebra. -/
theorem power_no_initial (I : Algebra power) : ¬ IsInitial I := by
  intro h
  obtain ⟨g, g_act, _⟩ := lambek h         -- g undoes the structure map
  exact cantor g (fun S => ⟨I.act S, congrFun g_act S⟩)
-- #endregion

/-! ## Why Lean is careful -/

-- #region bad
/-- Suppose there were a type `B` with a constructor `mk` that takes a function from `B`,
and a way to take that function out again. Then `False` would have a proof. -/
theorem no_such_type (B : Type) (mk : (B → False) → B) (unmk : B → (B → False))
    (back : ∀ f, unmk (mk f) = f) : False := by
  let self : B → False := fun b => unmk b b     -- apply the content of `b` to `b`
  have h : unmk (mk self) = self := back self
  exact self (mk self)
-- #endregion

-- #region tree
/-- A tree whose nodes have `P s` children, where `s : S` is the kind of the node. -/
inductive Tree (S : Type) (P : S → Type) where
  | node (s : S) (kids : P s → Tree S P)
-- #endregion

-- #region container
/-- The functor "a kind `s`, and one `X` for each place of that kind". -/
def shape (S : Type) (P : S → Type) : Functor Type Type where
  obj X := (s : S) × (P s → X)
  map f := fun ⟨s, k⟩ => ⟨s, fun p => f (k p)⟩
  map_id _ := rfl
  map_comp _ _ := rfl
-- #endregion

-- #region tree-initial
/-- "Put the layer on top", for trees. -/
def tree (S : Type) (P : S → Type) : Algebra (shape S P) where
  carrier := Tree S P
  act := fun ⟨s, k⟩ => .node s k

-- #endregion

-- #region run-tree
/-- The only recursion that is needed for all functors of this form. -/
def runTree {S : Type} {P : S → Type} (A : Algebra (shape S P)) : Tree S P → A.carrier
  | .node s k => A.act ⟨s, fun p => runTree A (k p)⟩
-- #endregion

-- #region tree-initial-proof
/-- Every functor of this form has an initial algebra. -/
theorem tree_initial (S : Type) (P : S → Type) : IsInitial (tree S P) where
  exist A := ⟨{ arrow := runTree A, comm := rfl }⟩
  unique A f g := by
    apply Algebra.Hom.ext
    funext (t : Tree S P)
    induction t with
    | node s k ih =>
      calc f.arrow (.node s k)
        _ = A.act ⟨s, fun p => f.arrow (k p)⟩ := congrFun f.comm ⟨s, k⟩
        _ = A.act ⟨s, fun p => g.arrow (k p)⟩ := by rw [funext ih]
        _ = g.arrow (.node s k) := (congrFun g.comm ⟨s, k⟩).symm
-- #endregion

/-! ## A small stack machine, for the exercise on compilers -/

-- #region machine
inductive Instr where
  | push (n : Nat)
  | add
  | mul

abbrev Stack := List Nat

/-- One instruction. `add` and `mul` replace the two topmost numbers by one. -/
def step : Instr → Stack → Stack
  | .push n, s           => n :: s
  | .add,    y :: x :: s => (x + y) :: s
  | .mul,    y :: x :: s => (x * y) :: s
  | _,       s           => s              -- too few numbers: do nothing

/-- A program is a list of instructions, carried out from left to right. -/
def run : List Instr → Stack → Stack
  | [],     s => s
  | i :: p, s => run p (step i s)
-- #endregion

-- #region compiler
/-- The compiler, one layer at a time: the holes already contain programs. -/
def compileOf : ExprF (List Instr) → List Instr
  | .num n   => [.push n]
  | .add l r => l ++ r ++ [.add]
  | .mul l r => l ++ r ++ [.mul]

/-- What a piece of an expression does to a stack, if its parts are such functions already. -/
def effectOf : ExprF (Stack → Stack) → (Stack → Stack)
  | .num n   => fun s => n :: s
  | .add f g => fun s => step .add (g (f s))
  | .mul f g => fun s => step .mul (g (f s))

abbrev compiler : Algebra exprF := ⟨List Instr, compileOf⟩
abbrev effect   : Algebra exprF := ⟨Stack → Stack, effectOf⟩
-- #endregion

end Cats.II.L8_1
