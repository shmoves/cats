/-
Lecture III 1.1: solutions.
-/
import Cats.III.L1_1.Defs
namespace Cats.III.L1_1.Solutions
open Cats Cats.III.L1_1 Cats.III.L1_1.Term
open Cats.II.L3_2 (Mon lists natAdd)
open Cats.II.L8_1 (MonF monF)

-- #region interpreter
theorem no_interpreter (interpret : Nat → (Nat → Nat)) :
    ¬ ∀ g : Nat → Nat, ∃ code, interpret code = g := by
  intro all
  obtain ⟨n, hn⟩ := fixed_point interpret all (fun n => n + 1)
  exact Nat.succ_ne_self n hn                      -- n + 1 = n is impossible
-- #endregion

-- #region pasting
theorem paste {C : Type} [Category C] {A B D A' B' D' : C}
    (f : A ⟶ B) (g : B ⟶ D) (f' : A' ⟶ B') (g' : B' ⟶ D')
    (a : A ⟶ A') (b : B ⟶ B') (d : D ⟶ D')
    (left : b ⊚ f = f' ⊚ a) (right : d ⊚ g = g' ⊚ b) :
    d ⊚ (g ⊚ f) = (g' ⊚ f') ⊚ a :=
  calc d ⊚ (g ⊚ f)
    _ = (d ⊚ g) ⊚ f := (Category.assoc _ _ _).symm
    _ = (g' ⊚ b) ⊚ f := by rw [right]
    _ = g' ⊚ (b ⊚ f) := Category.assoc _ _ _
    _ = g' ⊚ (f' ⊚ a) := by rw [left]
    _ = (g' ⊚ f') ⊚ a := (Category.assoc _ _ _).symm
-- #endregion

-- #region counts
def count (v : Bool) : Term Bool → Nat
  | var w   => if w = v then 1 else 0
  | unit    => 0
  | mul l r => count v l + count v r

theorem count_subst (v : Bool) (t : Term Bool) (σ : Bool → Term Bool) :
    count v (subst t σ) = count true t * count v (σ true) + count false t * count v (σ false) := by
  induction t with
  | var w => cases w <;> simp [subst, count]
  | unit => simp [subst, count]
  | mul l r hl hr =>
    show count v (subst l σ) + count v (subst r σ) = (_ + _) * _ + (_ + _) * _
    rw [hl, hr, Nat.add_mul, Nat.add_mul]
    omega
-- #endregion

-- #region letters-subst
theorem letters_subst {X Y : Type} (t : Term X) (σ : X → Term Y) :
    letters (subst t σ) = (letters t).flatMap (fun x => letters (σ x)) := by
  induction t with
  | var x => simp [subst, letters]
  | unit => rfl
  | mul l r hl hr =>
    show letters (subst l σ) ++ letters (subst r σ) = (letters l ++ letters r).flatMap _
    rw [hl, hr, List.flatMap_append]
-- #endregion

-- #region hidden
theorem hidden {A : Type} (h : Term A → A)
    (one : ∀ a, h (var a) = a)
    (two : ∀ tt, h (flattenTerm tt) = h (mapTerm h tt)) :
    ∃ act : MonF A → A, h = run ⟨A, act⟩ := by
  -- on one layer, let `act` do what `h` does with variables in the holes
  let act : MonF A → A
    | .unit    => h unit
    | .mul x y => h (mul (var x) (var y))
  refine ⟨act, ?_⟩
  funext t
  induction t with
  | var a => exact one a
  | unit => rfl
  | mul l r hl hr =>
    calc h (mul l r)
      _ = h (mul (var (h l)) (var (h r))) := two (mul (var l) (var r))
      _ = act (.mul (h l) (h r)) := rfl
      _ = act (.mul (run ⟨A, act⟩ l) (run ⟨A, act⟩ r)) := by rw [← hl, ← hr]
-- #endregion

-- #region prover
theorem long_law (M : Mon) (a b c : M.Carrier) :
    M.mul (M.mul a (M.mul M.one b)) (M.mul c (M.mul M.one a))
      = M.mul a (M.mul (M.mul b c) (M.mul a M.one)) :=
  -- the two sides, written as expressions with the variables 0, 1 and 2
  let s : Term Nat := mul (mul (var 0) (mul unit (var 1))) (mul (var 2) (mul unit (var 0)))
  let t : Term Nat := mul (var 0) (mul (mul (var 1) (var 2)) (mul (var 0) unit))
  have same : letters s = letters t := rfl         -- both are [0, 1, 2, 0]: a computation
  ((forced_iff s t).mpr same).holds M
    (fun i => match i with | 0 => a | 1 => b | _ => c)
-- #endregion

-- #region cores
-- One core from left to right, and two cores with half of the list each.
#guard ((1e16 + 1.0) + 1.0) + (-1e16) == (0.0 : Float)
#guard (1e16 + 1.0) + (1.0 + (-1e16)) == (0.0 : Float)
#guard 1e16 + ((1.0 + 1.0) + (-1e16)) == (2.0 : Float)
-- #endregion

end Cats.III.L1_1.Solutions
