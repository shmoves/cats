/-
Adjunctions, shared by part II.
-/
import Cats.NatTrans
namespace Cats

universe u₁ v₁ u₂ v₂

variable {C : Type u₁} [Category.{u₁, v₁} C] {D : Type u₂} [Category.{u₂, v₂} D]

-- #region adjunction
/-- `L` is left adjoint to `R`: a unit, a counit, and the two triangle identities. -/
structure Adjunction (L : Functor D C) (R : Functor C D) where
  unit   : NatTrans (Functor.id D) (R.comp L)
  counit : NatTrans (L.comp R) (Functor.id C)
  triangle_left  : ∀ d : D,
    (counit.app (L.obj d) : L.obj (R.obj (L.obj d)) ⟶ L.obj d) ⊚ L.map (unit.app d) = 𝟙 (L.obj d)
  triangle_right : ∀ c : C,
    R.map (counit.app c) ⊚ (unit.app (R.obj c) : R.obj c ⟶ R.obj (L.obj (R.obj c))) = 𝟙 (R.obj c)
-- #endregion

end Cats
