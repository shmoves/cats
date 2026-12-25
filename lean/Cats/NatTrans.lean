/-
Natural transformations and functor categories, shared by lectures 9.1 to 10.2.
-/
import Cats.Constructions
namespace Cats

universe u₁ v₁ u₂ v₂

variable {C : Type u₁} [Category.{u₁, v₁} C] {D : Type u₂} [Category.{u₂, v₂} D]

-- #region nat-trans
/-- One arrow `F A ⟶ G A` of `D` for every object `A` of `C`, such that every square commutes. -/
structure NatTrans (F G : Functor C D) where
  app : (A : C) → (F.obj A ⟶ G.obj A)
  naturality : ∀ {A B : C} (f : A ⟶ B), G.map f ⊚ app A = app B ⊚ F.map f
-- #endregion

-- #region nat-ext
/-- Two natural transformations are equal when all their components are. -/
theorem NatTrans.ext {F G : Functor C D} {α β : NatTrans F G}
    (h : ∀ A, α.app A = β.app A) : α = β := by
  cases α; cases β
  congr
  funext A
  exact h A
-- #endregion

-- #region nat-id
def NatTrans.id (F : Functor C D) : NatTrans F F where
  app A := 𝟙 (F.obj A)
  naturality f := by rw [Category.comp_id, Category.id_comp]
-- #endregion

-- #region nat-vcomp
/-- Vertical composition, component by component: `β.vcomp α` is "β after α". -/
def NatTrans.vcomp {F G H : Functor C D} (β : NatTrans G H) (α : NatTrans F G) : NatTrans F H where
  app A := β.app A ⊚ α.app A
  naturality f := by
    rw [← Category.assoc, β.naturality, Category.assoc, α.naturality, Category.assoc]
-- #endregion

-- #region functor-category
/-- The functor category `[C, D]`: objects are functors, arrows are natural transformations. -/
instance functorCategory : Category (Functor C D) where
  Hom := NatTrans
  id := NatTrans.id
  comp := NatTrans.vcomp
  id_comp _ := NatTrans.ext fun _ => Category.id_comp _
  comp_id _ := NatTrans.ext fun _ => Category.comp_id _
  assoc _ _ _ := NatTrans.ext fun _ => Category.assoc _ _ _
-- #endregion

end Cats
