/-
New categories and functors from old ones, shared by lectures 7.1 to 10.2.
-/
import Cats.Functor
namespace Cats

universe u₁ v₁ u₂ v₂ u₃ v₃

variable {C : Type u₁} [Category.{u₁, v₁} C] {D : Type u₂} [Category.{u₂, v₂} D]
  {E : Type u₃} [Category.{u₃, v₃} E]

-- #region functor-id
/-- The identity functor changes nothing. -/
def Functor.id (C : Type u₁) [Category.{u₁, v₁} C] : Functor C C where
  obj A := A
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl
-- #endregion

-- #region functor-comp
/-- `G.comp F` is "G after F", in the same order as `⊚`. -/
def Functor.comp (G : Functor D E) (F : Functor C D) : Functor C E where
  obj A := G.obj (F.obj A)
  map f := G.map (F.map f)
  map_id A := by rw [F.map_id, G.map_id]
  map_comp g f := by rw [F.map_comp, G.map_comp]
-- #endregion

-- #region product-category
/-- The product category: objects are pairs of objects, arrows are pairs of arrows. -/
instance productCategory (C : Type u₁) [Category.{u₁, v₁} C] (D : Type u₂) [Category.{u₂, v₂} D] :
    Category.{max u₁ u₂, max v₁ v₂} (C × D) where
  Hom P Q := (P.1 ⟶ Q.1) × (P.2 ⟶ Q.2)
  id P := (𝟙 P.1, 𝟙 P.2)
  comp g f := (g.1 ⊚ f.1, g.2 ⊚ f.2)
  id_comp f := by simp [Category.id_comp]
  comp_id f := by simp [Category.comp_id]
  assoc h g f := by simp [Category.assoc]
-- #endregion

-- #region bifunctor
/-- A bifunctor is an ordinary functor whose source is a product category. -/
abbrev Bifunctor (C : Type u₁) [Category.{u₁, v₁} C] (D : Type u₂) [Category.{u₂, v₂} D]
    (E : Type u₃) [Category.{u₃, v₃} E] := Functor (C × D) E
-- #endregion

-- #region opposite
/-- `Op C` has the same objects as `C`, wrapped, and every arrow turned round. -/
structure Op (C : Type u₁) where
  unop : C

instance opCategory {C : Type u₁} [Category.{u₁, v₁} C] : Category.{u₁, v₁} (Op C) where
  Hom A B := B.unop ⟶ A.unop
  id A := 𝟙 A.unop
  comp g f := Category.comp (Obj := C) f g
  id_comp f := Category.comp_id (Obj := C) f
  comp_id f := Category.id_comp (Obj := C) f
  assoc h g f := (Category.assoc (Obj := C) f g h).symm
-- #endregion

end Cats
