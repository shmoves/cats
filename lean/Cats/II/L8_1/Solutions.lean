/-
Lecture II 8.1: SOLUTIONS to the exercises.
-/
import Cats.II.L8_1.Defs
namespace Cats.II.L8_1.Solutions
open Cats Cats.I.L2_1 Cats.II.L8_1

universe u v

-- #region muls
/-- How many multiplications does the expression contain? -/
def mulsOf : ExprF Nat → Nat
  | .num _   => 0
  | .add l r => l + r
  | .mul l r => l + r + 1

example : evalWith ⟨Nat, mulsOf⟩ (.mul (.add (.num 2) (.num 3)) (.mul (.num 4) (.num 5))) = 2 := rfl
-- #endregion

-- #region algebra_iso
theorem algebra_iso {C : Type u} [Category.{u, v} C] {F : Functor C C} {A B : Algebra F}
    (h : A ⟶ B) (iso : IsIso h.arrow) : IsIso h := by
  obtain ⟨k, kh, hk⟩ := iso
  have comm : k ⊚ B.act = A.act ⊚ F.map k :=
    calc k ⊚ B.act
      _ = k ⊚ (B.act ⊚ 𝟙 (F.obj B.carrier)) := by rw [Category.comp_id]
      _ = k ⊚ (B.act ⊚ (F.map h.arrow ⊚ F.map k)) := by rw [← F.map_comp, hk, F.map_id]
      _ = k ⊚ ((B.act ⊚ F.map h.arrow) ⊚ F.map k) := by rw [Category.assoc B.act]
      _ = k ⊚ ((h.arrow ⊚ A.act) ⊚ F.map k) := by rw [h.comm]
      _ = (k ⊚ h.arrow) ⊚ (A.act ⊚ F.map k) := by rw [Category.assoc h.arrow, Category.assoc k]
      _ = A.act ⊚ F.map k := by rw [kh, Category.id_comp]
  exact ⟨⟨k, comm⟩, Algebra.Hom.ext kh, Algebra.Hom.ext hk⟩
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
    funext e
    cases e with
    | num n => rfl
    | add l r =>
      show (l + r == 0) = (l == 0 && r == 0)
      cases l <;> cases r <;> simp
    | mul l r =>
      show (l * r == 0) = (l == 0 || r == 0)
      cases l <;> cases r <;> simp

theorem zero_early_or_late (e : Expr) : (evalWith value e == 0) = evalWith zeroTest e := by
  have same : isZero ⊚ evalHom value = evalHom zeroTest := expr_initial.unique zeroTest _ _
  exact congrFun (congrArg Algebra.Hom.arrow same) e
-- #endregion

-- #region compiler
theorem run_append (p q : List Instr) (s : Stack) : run (p ++ q) s = run q (run p s) := by
  induction p generalizing s with
  | nil => rfl
  | cons i p ih => exact ih (step i s)

/-- Running a compiled program is an arrow of algebras. -/
def runHom : compiler ⟶ effect where
  arrow := run
  comm := by
    funext e
    cases e with
    | num n => rfl
    | add l r =>
      funext s
      show run (l ++ r ++ [.add]) s = step .add (run r (run l s))
      rw [run_append, run_append]
      rfl
    | mul l r =>
      funext s
      show run (l ++ r ++ [.mul]) s = step .mul (run r (run l s))
      rw [run_append, run_append]
      rfl

/-- So is "push the value". -/
def pushHom : value ⟶ effect where
  arrow := fun n s => n :: s
  comm := by funext e; cases e <;> rfl

theorem compiler_correct (e : Expr) (s : Stack) :
    run (evalWith compiler e) s = evalWith value e :: s := by
  have same : runHom ⊚ evalHom compiler = pushHom ⊚ evalHom value := expr_initial.unique effect _ _
  exact congrFun (congrFun (congrArg Algebra.Hom.arrow same) e) s
-- #endregion

-- #region two_layers
theorem two_layers {C : Type u} [Category.{u, v} C] {F : Functor C C} {I : Algebra F}
    (init : IsInitial I) : IsIso (I.act ⊚ F.map I.act) := by
  obtain ⟨g, ga, ag⟩ := lambek init
  refine ⟨F.map g ⊚ g, ?_, ?_⟩
  · calc (F.map g ⊚ g) ⊚ (I.act ⊚ F.map I.act)
      _ = F.map g ⊚ ((g ⊚ I.act) ⊚ F.map I.act) := by rw [Category.assoc, Category.assoc]
      _ = 𝟙 _ := by rw [ga, Category.id_comp, ← F.map_comp, ga, F.map_id]
  · calc (I.act ⊚ F.map I.act) ⊚ (F.map g ⊚ g)
      _ = I.act ⊚ ((F.map I.act ⊚ F.map g) ⊚ g) := by rw [Category.assoc, Category.assoc]
      _ = 𝟙 _ := by rw [← F.map_comp, ag, F.map_id, Category.id_comp, ag]
-- #endregion

-- #region least_closed
/-- `le` is an order on `P`, `f` is monotone, and `x` is the smallest element with `f x ≤ x`. -/
theorem least_closed {P : Type} (le : P → P → Prop) (antisymm : ∀ a b, le a b → le b a → a = b)
    (f : P → P) (mono : ∀ a b, le a b → le (f a) (f b))
    (x : P) (closed : le (f x) x) (least : ∀ y, le (f y) y → le x y) : f x = x := by
  have two : le (f (f x)) (f x) := mono (f x) x closed   -- f x is closed as well
  exact antisymm (f x) x closed (least (f x) two)
-- #endregion

-- #region no_double
theorem no_double {X : Type} (e : X → ((X → Prop) → Prop)) : ¬ ∀ T, ∃ x, e x = T := by
  intro surj
  -- `e' x` is the set S, if `e x` is the collection whose only member is S
  let e' : X → (X → Prop) := fun x y => ∃ S, e x = (fun S' => S' = S) ∧ S y
  apply cantor e'
  intro S
  obtain ⟨x, hx⟩ := surj (fun S' => S' = S)
  refine ⟨x, ?_⟩
  funext y
  apply propext
  constructor
  · intro ⟨S₂, h, hy⟩
    have : S = S₂ := (congrFun (hx.symm.trans h) S).mp rfl
    rw [this]; exact hy
  · intro hy
    exact ⟨S, hx, hy⟩
-- #endregion

end Cats.II.L8_1.Solutions
