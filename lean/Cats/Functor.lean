/-
Functors, shared by lectures 6.1, 6.2 and 7.1.
-/
import Cats.Category
namespace Cats

universe u₁ v₁ u₂ v₂

-- #region functor
/-- A functor sends objects to objects and arrows to arrows, and respects identities and `⊚`. -/
structure Functor (C : Type u₁) [Category.{u₁, v₁} C] (D : Type u₂) [Category.{u₂, v₂} D] where
  obj : C → D
  map : {A B : C} → (A ⟶ B) → (obj A ⟶ obj B)
  map_id   : ∀ A : C, map (𝟙 A) = 𝟙 (obj A)
  map_comp : ∀ {A B X : C} (g : B ⟶ X) (f : A ⟶ B), map (g ⊚ f) = map g ⊚ map f
-- #endregion

end Cats
