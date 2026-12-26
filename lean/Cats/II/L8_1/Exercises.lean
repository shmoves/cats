/-
Lecture II 8.1: EXERCISES. Replace each `sorry` with a definition or a proof.

Open the `lean/` folder in an editor with Lean support, or run `lake build` in it.
A finished exercise makes the "declaration uses `sorry`" warning disappear.

From `Cats/Algebra.lean`, for `A B : Algebra F` and `h : A ⟶ B`:
  `A.carrier`, `A.act`                         the carrier and the structure map
  `h.arrow : A.carrier ⟶ B.carrier`            the arrow of the category underneath
  `h.comm : h.arrow ⊚ A.act = B.act ⊚ F.map h.arrow`
  `Algebra.Hom.ext : f.arrow = g.arrow → f = g`
From `Defs.lean`:
  `init.exist X`, `init.unique X f g`          the two halves of `init : IsInitial I`
  `expr_initial : IsInitial syn`, `evalHom A : syn ⟶ A`
  `lambek`, `cantor`
From `Cats/Functor.lean`: `F.map_id A`, `F.map_comp g f`

Tactics that are enough for this file:
  `calc a = b := p` then `_ = c := q`   chain equations, as on paper
  `rw [h]`, `rw [← h]`   rewrite with an equation, left to right or right to left
  `funext x`             to show that two functions are equal, show it at an arbitrary x
  `congrFun h x`         from `h : p = q` get `p x = q x`
  `congrArg f h`         from `h : a = b` get `f a = f b`
  `obtain ⟨a, b⟩ := h`   take apart an "and" or an "exists"
  `cases e with`         one goal per constructor
-/
import Cats.II.L8_1.Defs
namespace Cats.II.L8_1.Exercises
open Cats Cats.I.L2_1 Cats.II.L8_1

universe u v

-- #region muls
/-- How many multiplications does the expression contain? -/
def mulsOf : ExprF Nat → Nat := sorry
-- #endregion

-- #region algebra_iso
theorem algebra_iso {C : Type u} [Category.{u, v} C] {F : Functor C C} {A B : Algebra F}
    (h : A ⟶ B) (iso : IsIso h.arrow) : IsIso h := by
  sorry
-- #endregion

-- #region zero_test
/-- "Is it 0?", answered layer by layer. -/
def zeroOf : ExprF Bool → Bool
  | .num n   => n == 0
  | .add l r => l && r
  | .mul l r => l || r

abbrev zeroTest : Algebra exprF := ⟨Bool, zeroOf⟩

/-- The question is an arrow of algebras. -/
def isZero : value ⟶ zeroTest where
  arrow := fun n => n == 0
  comm := by
    sorry

theorem zero_early_or_late (e : Expr) : (evalWith value e == 0) = evalWith zeroTest e := by
  sorry
-- #endregion

-- #region compiler
theorem run_append (p q : List Instr) (s : Stack) : run (p ++ q) s = run q (run p s) := by
  sorry

/-- Running a compiled program is an arrow of algebras. -/
def runHom : compiler ⟶ effect where
  arrow := run
  comm := by
    sorry

/-- So is "push the value". -/
def pushHom : value ⟶ effect where
  arrow := fun n s => n :: s
  comm := by
    sorry

theorem compiler_correct (e : Expr) (s : Stack) :
    run (evalWith compiler e) s = evalWith value e :: s := by
  sorry
-- #endregion

-- #region two_layers
theorem two_layers {C : Type u} [Category.{u, v} C] {F : Functor C C} {I : Algebra F}
    (init : IsInitial I) : IsIso (I.act ⊚ F.map I.act) := by
  sorry
-- #endregion

-- #region least_closed
/-- `le` is an order on `P`, `f` is monotone, and `x` is the smallest element with `f x ≤ x`. -/
theorem least_closed {P : Type} (le : P → P → Prop) (antisymm : ∀ a b, le a b → le b a → a = b)
    (f : P → P) (mono : ∀ a b, le a b → le (f a) (f b))
    (x : P) (closed : le (f x) x) (least : ∀ y, le (f y) y → le x y) : f x = x := by
  sorry
-- #endregion

-- #region no_double
theorem no_double {X : Type} (e : X → ((X → Prop) → Prop)) : ¬ ∀ T, ∃ x, e x = T := by
  sorry
-- #endregion

end Cats.II.L8_1.Exercises
