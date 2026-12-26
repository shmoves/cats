/-
Lecture III 3.2: EXERCISES. Replace each `sorry` with a proof or a definition.

Open the `lean/` folder in an editor with Lean support, or run `lake build` in it.
A finished exercise makes the "declaration uses `sorry`" warning disappear.

From the shared files and `Defs.lean`:
  `whiskerLeft G α`, `whiskerRight β F`    `G ⋆ α` and `β ⋆ F`
  `slide β α`                              two dots side by side may change places
  `NatTrans.ext h`                         equal, if all components are equal
  `eta adj a`, `eps adj d`                 unit and counit of an adjunction, with readable types
  `triangle_R adj d`, `eps_natural adj h`  a triangle identity; naturality of the counit
  `IsAlgebra m a`                          the two laws, `.unit` and `.mult`
  `fits_iff σ`                             the same two laws for lists, on elements

Tactics that are enough for this file:
  `calc a = b := p` then `_ = c := q`   chain equations, as on paper
  `rw [h]`, `rw [← h]`   rewrite with an equation, left to right or right to left
  `funext x`             to show that two functions are equal, show it at an arbitrary x
  `congrFun h x`         from `h : p = q` get `p x = q x`
  `congrArg f h`         from `h : p = q` get `f p = f q`
  `cases o with`         one goal per constructor
  `by_cases h : p`       one goal where `p` is true, and one where it is false
  `show t`               restate the goal as `t`, if the two are equal by computation
-/
import Cats.III.L3_2.Defs
namespace Cats.III.L3_2.Exercises
open Cats Cats.III.L3_2
open Cats.I.L10_1 (MonadOn listMonad listJoin listJoin_append)
open Cats.I.L4_1 (Partial)
open Cats.II.L5_2 (Pointed addDefault dropDefault optionAdj eta eps eps_natural triangle_L triangle_R)
open Cats.II.L6_2 (monadOf)
open Cats.II.L9_2 (IsAlgebra listM)

universe u₁ v₁ u₂ v₂

/-! ### Strips -/

section
variable {C : Type u₁} [Category.{u₁, v₁} C] {D : Type u₂} [Category.{u₂, v₂} D]
  {L : Functor C D} {R : Functor D C}

-- #region coassoc
/-- Two dots `η` side by side, in the region `C`. This is the heart of the comonad `L R`. -/
theorem units_slide (adj : Adjunction L R) (a : C) :
    (adj.unit.app (R.obj (L.obj a)) : R.obj (L.obj a) ⟶ R.obj (L.obj (R.obj (L.obj a)))) ⊚ adj.unit.app a
      = R.map (L.map (adj.unit.app a)) ⊚ adj.unit.app a := by
  sorry
-- #endregion

/-! ### Adjunctions for one monad -/

-- #region upstairs_algebra
/-- Every object upstairs leaves an algebra of the monad downstairs. -/
theorem upstairs_algebra (adj : Adjunction L R) (d : D) :
    IsAlgebra (monadOf adj) ⟨R.obj d, R.map (eps adj d)⟩ where
  unit := sorry
  mult := sorry
-- #endregion
end

-- #region into_pointed
/-- From partial functions to pointed types: `none` becomes a value like any other. -/
def intoPointed : Functor Partial Pointed where
  obj A := ⟨Option A.type, none⟩
  map f := ⟨fun o => sorry, sorry⟩
  map_id _ := sorry
  map_comp _ _ := sorry
-- #endregion

/-! ### Fair evaluators -/

-- #region option_fits
/-- For `Option`, the second law follows from the first. -/
theorem option_fits {A : Type} (σ : Option A → A) :
    IsAlgebra (monadOf optionAdj) ⟨A, σ⟩ ↔ ∀ a, σ (some a) = a := by
  sorry
-- #endregion

-- #region empty_invisible
/-- In a fair evaluator, the value of the empty list may be inserted anywhere. -/
theorem empty_invisible {A : Type} (σ : List A → A) (h : IsAlgebra listM ⟨A, σ⟩) (xs ys : List A) :
    σ (xs ++ σ [] :: ys) = σ (xs ++ ys) := by
  obtain ⟨one, flat⟩ := (fits_iff σ).mp h
  have wrap : ∀ zs : List A, (zs.map fun z => [z]).map σ = zs := by
    sorry
  have join : ∀ zs : List A, listJoin (zs.map fun z => [z]) = zs := by
    sorry
  sorry
-- #endregion

-- #region first_nonzero_fits
theorem firstNonzero_fits : IsAlgebra listM ⟨Nat, firstNonzero⟩ := by
  sorry
-- #endregion

section
variable {C : Type u₁} [Category.{u₁, v₁} C] {T : Functor C C}

-- #region unit_from_mult
/-- If `σ` obeys the second law, and can be cancelled on the right, it obeys the first. -/
theorem unit_from_mult (m : MonadOn T) {a : C} (σ : T.obj a ⟶ a)
    (mult : σ ⊚ m.join a = σ ⊚ T.map σ)
    (epi : ∀ {x : C} (g h : a ⟶ x), g ⊚ σ = h ⊚ σ → g = h) :
    σ ⊚ m.ret a = 𝟙 a := by
  sorry
-- #endregion
end

end Cats.III.L3_2.Exercises
