/-
The Eilenberg-Moore category of a monad. Shared by III 3.2 to 5.1.
`IsAlgebra m a` (II 9.2) says that the algebra `a` of the functor `T` obeys the two laws of the monad `m`.
-/
import Cats.II.L9_2.Defs
namespace Cats

open I.L10_1 (MonadOn)
open II.L9_2 (IsAlgebra)

universe u v

variable {C : Type u} [Category.{u, v} C] {T : Functor C C}

-- #region em
/-- An algebra of the monad `m`: an algebra of its functor, together with the two laws. -/
structure EM (m : MonadOn T) where
  alg  : Algebra T
  laws : IsAlgebra m alg
-- #endregion

-- #region em-category
/-- The arrows are all arrows of algebras of the functor. The laws add no condition to them. -/
instance emCategory (m : MonadOn T) : Category (EM m) where
  Hom a b := a.alg ⟶ b.alg
  id a := 𝟙 a.alg
  comp g f := Category.comp (Obj := Algebra T) g f
  id_comp f := Category.id_comp (Obj := Algebra T) f
  comp_id f := Category.comp_id (Obj := Algebra T) f
  assoc h g f := Category.assoc (Obj := Algebra T) h g f
-- #endregion

end Cats
