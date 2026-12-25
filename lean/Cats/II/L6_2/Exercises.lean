/-
Lecture II 6.2: EXERCISES. Replace each `sorry` with a proof or a definition.

Open the `lean/` folder in an editor with Lean support, or run `lake build` in it.
A finished exercise makes the "declaration uses `sorry`" warning disappear.

From `Defs.lean`:
  `F`, `U`, `freeForget : Adjunction F U`       free and forgetful, for monoids
  `h.toFun`, `h.map_one`, `h.map_mul a b`       a homomorphism `h : M ⟶ N` and its two laws
  `toRight adj h`, `toLeft adj q`               the two directions between the hom-sets
  `up_down adj h : toLeft adj (toRight adj h) = h`,  `down_up adj q`
  `wrap adj d`, `eval adj c`                    unit and counit, with readable types
  `eval_nat adj h : h ⊚ eval adj c = eval adj c' ⊚ L.map (R.map h)`

Tactics that are enough for this file:
  `calc a = b := p` then `_ = c := q`   chain equations, as on paper
  `rw [h]`, `rw [← h]`   rewrite with an equation, left to right or right to left
  `funext x`             to show that two functions are equal, show it at an arbitrary x
  `congrFun h x`         from `h : p = q` get `p x = q x`
  `obtain ⟨a, b⟩ := h`   take apart an "and" or an "exists"
  `cases o with`         one goal per constructor; `cases h` also closes impossible equations
  `show t`               restate the goal as `t`, if the two are equal by computation
  `omega`                settle (in)equalities between sums of numbers, also with `/ 2` and `% 2`
-/
import Cats.II.L6_2.Defs
namespace Cats.II.L6_2.Exercises
open Cats Cats.I.L2_1 Cats.I.L10_1 Cats.II.L6_2

/-! ### Free monoids and the hom-sets -/

-- #region one_generator
/-- An arrow out of the free monoid on one generator is the choice of one element. -/
theorem one_generator (M : Mon) (m : M.Carrier) :
    ∃ h : F.obj Unit ⟶ M, h.toFun [()] = m ∧ ∀ k : F.obj Unit ⟶ M, k.toFun [()] = m → k = h := by
  sorry
-- #endregion

-- #region evaluate_not_iso
theorem evaluate_not_iso (M : Mon) : ¬ IsIso (evaluate M) := by
  sorry
-- #endregion

-- #region forget_faithful
theorem forget_faithful {M N : Mon} (g h : M ⟶ N) (e : U.map g = U.map h) : g = h := by
  sorry

theorem forget_not_full : ¬ ∃ h : natAdd ⟶ natAdd, U.map h = Nat.succ := by
  sorry
-- #endregion

/-! ### Free, elsewhere -/

-- #region pointed_adj
def pointedAdj : Adjunction addPoint forgetPoint where
  unit   := { app := fun _ x => sorry, naturality := sorry }
  counit := { app := fun P => ⟨orPoint P, rfl⟩, naturality := sorry }
  triangle_left  := sorry
  triangle_right := sorry

/-- Its monad flattens two layers of `Option`. -/
theorem pointed_join (X : Type) : (monadOf pointedAdj).μ.app X = @optJoin X := by
  sorry
-- #endregion

-- #region chaotic_adj
/-- Here the forgetful functor is the *left* adjoint. -/
def chaoticAdj : Adjunction forgetOrder chaotic where
  unit   := { app := fun _ => ⟨fun x => x, sorry⟩, naturality := sorry }
  counit := { app := fun _ x => sorry, naturality := sorry }
  triangle_left  := sorry
  triangle_right := sorry
-- #endregion

-- #region no_free_nonempty
/-- No non-empty type has exactly one function to every non-empty type. -/
theorem no_free_nonempty (E : Type) [Nonempty E]
    (one : ∀ (N : Type) [Nonempty N] (g h : E → N), g = h) : False := by
  sorry
-- #endregion

/-! ### Monads from adjunctions -/

-- #region round_adj
def roundAdj : Adjunction half double where
  unit   := { app := fun n => ⟨show n.val ≤ 2 * ((n.val + 1) / 2) by sorry⟩, naturality := sorry }
  counit := { app := fun k => ⟨show (2 * k.val + 1) / 2 ≤ k.val by sorry⟩, naturality := sorry }
  triangle_left  := sorry
  triangle_right := sorry

/-- Its monad rounds up to an even number, as `roundUp` in I 10.1. -/
theorem round_monad (n : Up) : ((double.comp half).obj n).val = roundUp n.val := by
  sorry
-- #endregion

-- #region parity_empty
theorem parity_empty {X : Type} (h : parity ⟶ F.obj X) : h.toFun true = ([] : List X) := by
  sorry
-- #endregion

-- #region bind_free
theorem bind_free {X Y : Type} (f : X → List Y) (xs : List X) :
    (toLeft freeForget (c := F.obj Y) f).toFun xs = listBind xs f := by
  sorry
-- #endregion

-- #region upstairs
section
universe u₁ v₁ u₂ v₂
variable {C : Type u₁} [Category.{u₁, v₁} C] {D : Type u₂} [Category.{u₂, v₂} D]
  {L : Functor D C} {R : Functor C D}

/-- Seen from upstairs, the fish is ordinary composition. -/
theorem upstairs (adj : Adjunction L R) {x y z : D}
    (g : y ⟶ R.obj (L.obj z)) (f : x ⟶ R.obj (L.obj y)) :
    toLeft adj (after adj g f) = toLeft adj g ⊚ toLeft adj f := by
  sorry
end
-- #endregion

end Cats.II.L6_2.Exercises
