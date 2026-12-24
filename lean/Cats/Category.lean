/-
The definition of a category, from scratch (no Mathlib), shared by all lectures.
-/
namespace Cats

universe u v

-- #region category
/-- `Obj` is the collection of objects; `Hom A B` is the type of arrows from `A` to `B`. -/
class Category (Obj : Type u) where
  Hom  : Obj → Obj → Type v
  id   : (A : Obj) → Hom A A
  comp : {A B C : Obj} → Hom B C → Hom A B → Hom A C
  id_comp : ∀ {A B : Obj} (f : Hom A B), comp (id B) f = f
  comp_id : ∀ {A B : Obj} (f : Hom A B), comp f (id A) = f
  assoc   : ∀ {A B C D : Obj} (h : Hom C D) (g : Hom B C) (f : Hom A B),
              comp (comp h g) f = comp h (comp g f)
-- #endregion

/-- `A ⟶ B` is the type of arrows from `A` to `B`. -/
infixr:10 " ⟶ " => Category.Hom
/-- `g ⊚ f` is "g after f". Plain `∘` stays reserved for ordinary Lean functions. -/
infixr:80 " ⊚ " => Category.comp
/-- `𝟙 A` is the identity arrow on `A`. -/
notation "𝟙" => Category.id

-- #region type-category
/-- Lean's types and functions form a category. All three laws hold by definition (`rfl`). -/
instance typeCategory : Category Type where
  Hom A B := A → B
  id _    := fun a => a
  comp g f := fun a => g (f a)
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl
-- #endregion

end Cats
