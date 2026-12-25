/-
Lecture 7.1: exercises. Replace each `sorry`. Solutions are in `Solutions.lean`.
-/
import Cats.I.L7_1.Defs
namespace Cats.I.L7_1.Exercises
open Cats Cats.I.L2_1 Cats.I.L7_1

universe u₁ v₁ u₂ v₂ u₃ v₃

variable {C : Type u₁} [Category.{u₁, v₁} C] {D : Type u₂} [Category.{u₂, v₂} D]
  {E : Type u₃} [Category.{u₃, v₃} E]

-- #region safe_tail_map
theorem safe_tail_map {A B : Type} (f : A → B) (xs : List A) :
    safeTail (List.map f xs) = Option.map (List.map f) (safeTail xs) := by
  sorry
-- #endregion

-- #region faithful_comp
theorem faithful_comp (G : Functor D E) (F : Functor C D)
    (hG : Faithful G) (hF : Faithful F) : Faithful (G.comp F) := by
  sorry

theorem faithful_of_comp (G : Functor D E) (F : Functor C D)
    (h : Faithful (G.comp F)) : Faithful F := by
  sorry
-- #endregion

-- #region iso_pair
theorem iso_pair {A A' : C} {B B' : D} (f : A ⟶ A') (g : B ⟶ B') :
    IsIso (Obj := C × D) (A := (A, B)) (B := (A', B')) (f, g) ↔ IsIso f ∧ IsIso g := by
  sorry
-- #endregion

-- #region cat_product
/-- Two functors out of `E` give one functor into the product category. -/
def both (F : Functor E C) (G : Functor E D) : Functor E (C × D) where
  obj X := (F.obj X, G.obj X)
  map h := (F.map h, G.map h)
  map_id X     := sorry
  map_comp k h := sorry

theorem both_unique (F : Functor E C) (G : Functor E D) (M : Functor E (C × D))
    (h₁ : fstF.comp M = F) (h₂ : sndF.comp M = G) : M = both F G := by
  sorry
-- #endregion

-- #region sum_bifunctor
def sumBi : Bifunctor Type Type Type where
  obj P := P.1 ⊕ P.2
  map h := sorry
  map_id _     := sorry
  map_comp _ _ := sorry
-- #endregion

-- #region fix_second
/-- Hold the second argument at `B`. -/
def fixSecond (F : Bifunctor C D E) (B : D) : Functor C E where
  obj A := F.obj (A, B)
  map {A A'} f := F.map (A := (A, B)) (B := (A', B)) (f, 𝟙 B)
  map_id A := sorry
  map_comp f' f := sorry
-- #endregion

-- #region to_bifunctor
/-- Separately functorial, plus interchange: that is a bifunctor. -/
def toBifunctor (S : Separate C D E) (swap : S.Interchange) : Bifunctor C D E where
  obj P := S.obj P.1 P.2
  map {P Q} h := S.right Q.1 h.2 ⊚ S.left h.1 P.2
  map_id P := by
    show S.right P.1 (𝟙 P.2) ⊚ S.left (𝟙 P.1) P.2 = _
    sorry
  map_comp {P Q R} k h := by
    show S.right R.1 (k.2 ⊚ h.2) ⊚ S.left (k.1 ⊚ h.1) P.2
       = (S.right R.1 k.2 ⊚ S.left k.1 Q.2) ⊚ (S.right Q.1 h.2 ⊚ S.left h.1 P.2)
    sorry
-- #endregion

-- #region logs
theorem logs_interchange (M : Type) [Log M] :
    (loggedPair M).Interchange ↔ ∀ x y : M, Log.op x y = Log.op y x := by
  sorry
-- #endregion

-- #region times_pair
theorem times_pair {X A A' B B' : C} (P : ProductOf A B) (P' : ProductOf A' B')
    (f : A ⟶ A') (g : B ⟶ B') (h : X ⟶ A) (k : X ⟶ B) :
    times P P' f g ⊚ P.pair h k = P'.pair (f ⊚ h) (g ⊚ k) := by
  sorry
-- #endregion

-- #region plus_laws
theorem plus_id {A B : C} (S : CoproductOf A B) : plus S S (𝟙 A) (𝟙 B) = 𝟙 S.obj := by
  sorry

theorem plus_comp {A A' A'' B B' B'' : C}
    (S : CoproductOf A B) (S' : CoproductOf A' B') (S'' : CoproductOf A'' B'')
    (f' : A' ⟶ A'') (f : A ⟶ A') (g' : B' ⟶ B'') (g : B ⟶ B') :
    plus S S'' (f' ⊚ f) (g' ⊚ g) = plus S' S'' f' g' ⊚ plus S S' f g := by
  sorry
-- #endregion

end Cats.I.L7_1.Exercises
