/-
Algebras and coalgebras of an endofunctor, and comonads. Shared by II 7.1 to 9.2.
-/
import Cats.NatTrans
namespace Cats

universe u v

variable {C : Type u} [Category.{u, v} C]

-- #region algebra
/-- An algebra of `F`: a carrier and an arrow that evaluates one layer of `F`. -/
structure Algebra (F : Functor C C) where
  carrier : C
  act     : F.obj carrier ⟶ carrier
-- #endregion

-- #region algebra-hom
/-- An arrow of algebras: evaluate and then map, or map inside and then evaluate. -/
structure Algebra.Hom {F : Functor C C} (A B : Algebra F) where
  arrow : A.carrier ⟶ B.carrier
  comm  : arrow ⊚ A.act = B.act ⊚ F.map arrow
-- #endregion

theorem Algebra.Hom.ext {F : Functor C C} {A B : Algebra F} {f g : Algebra.Hom A B}
    (h : f.arrow = g.arrow) : f = g := by
  cases f; cases g; cases h; rfl

-- #region algebra-category
instance algebraCategory (F : Functor C C) : Category (Algebra F) where
  Hom := Algebra.Hom
  id A := ⟨𝟙 A.carrier, by rw [F.map_id, Category.id_comp, Category.comp_id]⟩
  comp g f := ⟨g.arrow ⊚ f.arrow, by
    rw [Category.assoc, f.comm, ← Category.assoc, g.comm, Category.assoc, F.map_comp]⟩
  id_comp _ := Algebra.Hom.ext (Category.id_comp _)
  comp_id _ := Algebra.Hom.ext (Category.comp_id _)
  assoc _ _ _ := Algebra.Hom.ext (Category.assoc _ _ _)
-- #endregion

-- #region coalgebra
/-- A coalgebra of `F`: a carrier and an arrow that unfolds one layer of `F`. -/
structure Coalgebra (F : Functor C C) where
  carrier : C
  coact   : carrier ⟶ F.obj carrier
-- #endregion

-- #region coalgebra-hom
structure Coalgebra.Hom {F : Functor C C} (A B : Coalgebra F) where
  arrow : A.carrier ⟶ B.carrier
  comm  : B.coact ⊚ arrow = F.map arrow ⊚ A.coact
-- #endregion

theorem Coalgebra.Hom.ext {F : Functor C C} {A B : Coalgebra F} {f g : Coalgebra.Hom A B}
    (h : f.arrow = g.arrow) : f = g := by
  cases f; cases g; cases h; rfl

-- #region coalgebra-category
instance coalgebraCategory (F : Functor C C) : Category (Coalgebra F) where
  Hom := Coalgebra.Hom
  id A := ⟨𝟙 A.carrier, by rw [F.map_id, Category.id_comp, Category.comp_id]⟩
  comp g f := ⟨g.arrow ⊚ f.arrow, by
    rw [← Category.assoc, g.comm, Category.assoc, f.comm, ← Category.assoc, F.map_comp]⟩
  id_comp _ := Coalgebra.Hom.ext (Category.id_comp _)
  comp_id _ := Coalgebra.Hom.ext (Category.comp_id _)
  assoc _ _ _ := Coalgebra.Hom.ext (Category.assoc _ _ _)
-- #endregion

-- #region comonad
/-- A comonad on `W`: a way to look at the focus, and a way to put every view in its place. -/
structure ComonadOn (W : Functor C C) where
  extract   : NatTrans W (Functor.id C)
  duplicate : NatTrans W (W.comp W)
  counit_left  : ∀ A : C,
    (extract.app (W.obj A) : W.obj (W.obj A) ⟶ W.obj A) ⊚ duplicate.app A = 𝟙 (W.obj A)
  counit_right : ∀ A : C, W.map (extract.app A) ⊚ duplicate.app A = 𝟙 (W.obj A)
  coassoc : ∀ A : C,
    (duplicate.app (W.obj A) : W.obj (W.obj A) ⟶ W.obj (W.obj (W.obj A))) ⊚ duplicate.app A
      = W.map (duplicate.app A) ⊚ duplicate.app A
-- #endregion

end Cats
