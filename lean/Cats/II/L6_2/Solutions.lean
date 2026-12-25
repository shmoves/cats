/-
Lecture II 6.2: SOLUTIONS. Spoilers! Work in `Exercises.lean` first.
-/
import Cats.II.L6_2.Defs
namespace Cats.II.L6_2.Solutions
open Cats Cats.I.L2_1 Cats.I.L10_1 Cats.II.L6_2

/-! ### Free monoids and the hom-sets -/

-- #region one_generator
/-- An arrow out of the free monoid on one generator is the choice of one element. -/
theorem one_generator (M : Mon) (m : M.Carrier) :
    ∃ h : F.obj Unit ⟶ M, h.toFun [()] = m ∧ ∀ k : F.obj Unit ⟶ M, k.toFun [()] = m → k = h := by
  refine ⟨toLeft freeForget (fun _ => m), M.mul_one m, ?_⟩
  intro k hk
  have same : toRight freeForget k = fun _ => m := funext fun _ => hk
  calc k
    _ = toLeft freeForget (toRight freeForget k) := (up_down freeForget k).symm
    _ = toLeft freeForget (fun _ => m) := by rw [same]
-- #endregion

-- #region evaluate_not_iso
theorem evaluate_not_iso (M : Mon) : ¬ IsIso (evaluate M) := by
  intro ⟨g, gh, _⟩
  -- `[e]` and `[]` have the same value …
  have same : (evaluate M).toFun [M.one] = (evaluate M).toFun [] := M.mul_one M.one
  -- … so a way back would make them equal.
  have back (ms : List M.Carrier) : g.toFun ((evaluate M).toFun ms) = ms :=
    congrFun (congrArg MonHom.toFun gh) ms
  have clash : [M.one] = [] := (back _).symm.trans ((congrArg g.toFun same).trans (back _))
  cases clash
-- #endregion

-- #region forget_faithful
theorem forget_faithful {M N : Mon} (g h : M ⟶ N) (e : U.map g = U.map h) : g = h :=
  MonHom.ext e

theorem forget_not_full : ¬ ∃ h : natAdd ⟶ natAdd, U.map h = Nat.succ := by
  intro ⟨h, e⟩
  have zero : h.toFun (0 : Nat) = (0 : Nat) := h.map_one
  have one  : h.toFun (0 : Nat) = (1 : Nat) := congrFun e (0 : Nat)
  cases zero.symm.trans one
-- #endregion

/-! ### Free, elsewhere -/

-- #region pointed_adj
def pointedAdj : Adjunction addPoint forgetPoint where
  unit   := { app := fun _ x => some x, naturality := fun _ => rfl }
  counit :=
    { app := fun P => ⟨orPoint P, rfl⟩
      naturality := fun h => PointedHom.ext (funext fun o => by
        cases o with
        | none => exact h.map_point
        | some p => rfl) }
  triangle_left _ := PointedHom.ext (funext fun o => by cases o <;> rfl)
  triangle_right _ := rfl

/-- Its monad flattens two layers of `Option`. -/
theorem pointed_join (X : Type) : (monadOf pointedAdj).μ.app X = @optJoin X := by
  funext o
  cases o with
  | none => rfl
  | some o => cases o <;> rfl
-- #endregion

-- #region chaotic_adj
/-- Here the forgetful functor is the *left* adjoint. -/
def chaoticAdj : Adjunction forgetOrder chaotic where
  unit   := { app := fun _ => ⟨fun x => x, fun _ => trivial⟩, naturality := fun _ => rfl }
  counit := { app := fun _ x => x, naturality := fun _ => rfl }
  triangle_left _ := rfl
  triangle_right _ := rfl
-- #endregion

-- #region no_free_nonempty
/-- No non-empty type has exactly one function to every non-empty type. -/
theorem no_free_nonempty (E : Type) [Nonempty E]
    (one : ∀ (N : Type) [Nonempty N] (g h : E → N), g = h) : False := by
  obtain ⟨x⟩ := (inferInstance : Nonempty E)
  have e : (fun _ : E => true) = (fun _ => false) := one Bool _ _
  cases congrFun e x
-- #endregion

/-! ### Monads from adjunctions -/

-- #region round_adj
def roundAdj : Adjunction half double where
  unit :=
    { app := fun n => ⟨show n.val ≤ 2 * ((n.val + 1) / 2) by omega⟩
      naturality := fun _ => rfl }
  counit :=
    { app := fun k => ⟨show (2 * k.val + 1) / 2 ≤ k.val by omega⟩
      naturality := fun _ => rfl }
  triangle_left _ := rfl
  triangle_right _ := rfl

/-- Its monad rounds up to an even number, as `roundUp` in I 10.1. -/
theorem round_monad (n : Up) : ((double.comp half).obj n).val = roundUp n.val := by
  show 2 * ((n.val + 1) / 2) = n.val + n.val % 2
  omega
-- #endregion

-- #region parity_empty
theorem parity_empty {X : Type} (h : parity ⟶ F.obj X) : h.toFun true = ([] : List X) := by
  let w : List X := h.toFun true
  have step : h.toFun (parity.mul true true) = w ++ w := h.map_mul true true
  have unit : h.toFun (parity.mul true true) = ([] : List X) := h.map_one    -- 1 + 1 is 0
  have twice : w ++ w = [] := step.symm.trans unit
  exact (List.append_eq_nil_iff.mp twice).1
-- #endregion

-- #region bind_free
theorem bind_free {X Y : Type} (f : X → List Y) (xs : List X) :
    (toLeft freeForget (c := F.obj Y) f).toFun xs = listBind xs f := by
  show multiply (lists Y) (xs.map f) = listJoin (xs.map f)
  exact congrFun (list_join Y) (xs.map f)
-- #endregion

-- #region upstairs
section
universe u₁ v₁ u₂ v₂
variable {C : Type u₁} [Category.{u₁, v₁} C] {D : Type u₂} [Category.{u₂, v₂} D]
  {L : Functor D C} {R : Functor C D}

/-- Seen from upstairs, the fish is ordinary composition. -/
theorem upstairs (adj : Adjunction L R) {x y z : D}
    (g : y ⟶ R.obj (L.obj z)) (f : x ⟶ R.obj (L.obj y)) :
    toLeft adj (after adj g f) = toLeft adj g ⊚ toLeft adj f :=
  calc eval adj (L.obj z) ⊚ L.map (R.map (eval adj (L.obj z)) ⊚ R.map (L.map g) ⊚ f)
    _ = eval adj (L.obj z) ⊚ L.map (R.map (toLeft adj g) ⊚ f) := by
          rw [← Category.assoc (R.map _) (R.map _) f, ← R.map_comp]; rfl
    _ = (eval adj (L.obj z) ⊚ L.map (R.map (toLeft adj g))) ⊚ L.map f := by
          rw [L.map_comp, Category.assoc]
    _ = (toLeft adj g ⊚ eval adj (L.obj y)) ⊚ L.map f := by rw [eval_nat]
    _ = toLeft adj g ⊚ toLeft adj f := Category.assoc _ _ _
end
-- #endregion

end Cats.II.L6_2.Solutions
