/-
Lecture III 4.1: EXERCISES. Replace each `sorry` with a proof or a definition.

Open the `lean/` folder in an editor with Lean support, or run `lake build` in it.
A finished exercise makes the "declaration uses `sorry`" warning disappear.

From the shared files and `Defs.lean`:
  `whiskerLeft G α`, `whiskerRight α F`   `G ⋆ α` (lift) and `α ⋆ F` (shift)
  `slide β α`                             two dots side by side may change places
  `point a`, `dot f`                      the object `a` and the arrow `f`, as a string and a dot
  `NatTrans.ext h`                        equal, if all components are equal
  `IsAlgebra m A`                         the two laws, `.unit` and `.mult`
  `pressM`                                the monad of the lamp: a value and a pending press

Tactics that are enough for this file:
  `calc a = b := p` then `_ = c := q`   chain equations, as on paper
  `rw [h]`, `rw [← h]`   rewrite with an equation, left to right or right to left
  `funext x`             to show that two functions are equal, show it at an arbitrary x
  `congrFun h x`         from `h : p = q` get `p x = q x`
  `congrArg f h`         from `h : p = q` get `f p = f q`
  `show t`               restate the goal as `t`, if the two are equal by computation
-/
import Cats.III.L4_1.Defs
namespace Cats.III.L4_1.Exercises
open Cats Cats.III.L4_1
open Cats.I.L9_2 (listF optionF first)
open Cats.I.L10_1 (MonadOn listMonad listJoin)
open Cats.II.L9_2 (IsAlgebra listM)

universe u₁ v₁ u₂ v₂ u₃ v₃ u₄ v₄

section whiskers
variable {B : Type u₄} [Category.{u₄, v₄} B] {C : Type u₁} [Category.{u₁, v₁} C]
  {D : Type u₂} [Category.{u₂, v₂} D] {E : Type u₃} [Category.{u₃, v₃} E]

-- #region both_sides
/-- Lift first or shift first: the same component, `H (α at F b)`. -/
theorem both_sides (H : Functor D E) {G G' : Functor C D} (α : NatTrans G G') (F : Functor B C) (b : B) :
    (whiskerRight (whiskerLeft H α) F).app b = H.map (α.app (F.obj b)) ∧
    (whiskerLeft H (whiskerRight α F)).app b = H.map (α.app (F.obj b)) := by
  sorry
-- #endregion

-- #region square_from_slide
/-- The naturality square of `α`, read off from two dots that slide past each other. -/
theorem square_from_slide {G G' : Functor C D} (α : NatTrans G G') {a b : C} (f : a ⟶ b) :
    G'.map f ⊚ α.app a = α.app b ⊚ G.map f := by
  sorry
-- #endregion

end whiskers

-- #region other_family
/-- The first entry of every row, and then the list in reverse order. -/
def backwards : NatTrans (listF.comp listF) (listF.comp optionF) where
  app _ := fun xss => (xss.map List.head?).reverse
  naturality f := by
    sorry

theorem backwards_is_no_lift : backwards ≠ whiskerLeft listF first := by
  sorry
-- #endregion

section monads
variable {C : Type u₁} [Category.{u₁, v₁} C] {T : Functor C C}

-- #region shift_is_lift
/-- If wrapping the whole is wrapping inside, then flattening can be undone. -/
theorem shift_is_lift (m : MonadOn T)
    (h : ∀ a, (m.η.app (T.obj a) : T.obj a ⟶ T.obj (T.obj a)) = T.map (m.η.app a)) (a : C) :
    (m.η.app (T.obj a) : T.obj a ⟶ T.obj (T.obj a)) ⊚ m.μ.app a = 𝟙 (T.obj (T.obj a)) := by
  sorry
-- #endregion

-- #region wrong_wrap
/-- `T σ` after `η` at `T a` is not the identity: it is `η` after `σ`. -/
theorem wrong_wrap (m : MonadOn T) (A : Algebra T) :
    T.map A.act ⊚ (m.η.app (T.obj A.carrier) : T.obj A.carrier ⟶ T.obj (T.obj A.carrier))
      = m.η.app A.carrier ⊚ A.act := by
  sorry
-- #endregion

-- #region all_at_once
/-- A natural family `T ⇒ Id` is an algebra on every object, and every arrow respects them. -/
def allAtOnce (e : NatTrans T (Functor.id C)) : Functor C (Algebra T) where
  obj a := ⟨a, e.app a⟩
  map f := ⟨f, sorry⟩
  map_id _ := rfl
  map_comp _ _ := rfl
-- #endregion

-- #region family_of_algebras
/-- `σ : T A ⇒ A` for a *functor* `A`, with both laws. Then every `A x` carries an algebra of the monad … -/
theorem each_is_algebra {X : Type u₂} [Category.{u₂, v₂} X] (m : MonadOn T) (A : Functor X C)
    (σ : NatTrans (T.comp A) A)
    (unit : σ.vcomp (whiskerRight m.η A) = NatTrans.id A)
    (mult : σ.vcomp (whiskerRight m.μ A) = σ.vcomp (whiskerLeft T σ)) (x : X) :
    IsAlgebra m ⟨A.obj x, σ.app x⟩ where
  unit := sorry
  mult := sorry

/-- … and every `A f` is an arrow of algebras. -/
def each_is_arrow {X : Type u₂} [Category.{u₂, v₂} X] (A : Functor X C)
    (σ : NatTrans (T.comp A) A) {x y : X} (f : x ⟶ y) :
    (⟨A.obj x, σ.app x⟩ : Algebra T) ⟶ ⟨A.obj y, σ.app y⟩ where
  arrow := A.map f
  comm  := sorry
-- #endregion

end monads

-- #region constant
/-- "Always `c`" obeys the second law, whatever the monad is. -/
theorem constant_mult {T : Functor Type Type} (m : MonadOn T) {A : Type} (c : A) :
    let σ : T.obj A → A := fun _ => c
    (fun x => σ (m.μ.app A x)) = (fun x => σ (T.map σ x)) := by
  sorry

/-- It obeys the first law only if there is no other value than `c`. -/
theorem constant_unit {T : Functor Type Type} (m : MonadOn T) {A : Type} (c : A)
    (h : IsAlgebra m ⟨A, fun _ => c⟩) (x : A) : x = c := by
  sorry
-- #endregion

-- #region press_twice
/-- For every fair evaluator of the lamp monad, on any type: two presses cancel. -/
theorem press_twice {A : Type} (σ : A × Bool → A) (h : IsAlgebra pressM ⟨A, σ⟩) (x : A) :
    σ (σ (x, true), true) = x := by
  sorry
-- #endregion

end Cats.III.L4_1.Exercises
