/-
The hom-functors, shared by part II.
`Type` is the category of Lean's small types, so `C` must have its arrows in `Type`.
-/
import Cats.Constructions
namespace Cats

universe u

variable {C : Type u} [Category.{u, 0} C]

-- #region hom-from
/-- `C(a, -)`: arrows out of `a`. An arrow `f` acts by composing after. -/
def homFrom (a : C) : Functor C Type where
  obj x := a ⟶ x
  map f := fun h => f ⊚ h
  map_id x := by funext h; exact Category.id_comp h
  map_comp g f := by funext h; exact Category.assoc g f h
-- #endregion

-- #region hom-to
/-- `C(-, b)`: arrows into `b`. An arrow `f` acts by composing before, so the source is `Op C`. -/
def homTo (b : C) : Functor (Op C) Type where
  obj x := x.unop ⟶ b
  map {x y} f := fun (h : x.unop ⟶ b) => Category.comp (Obj := C) h f
  map_id x := by funext h; exact Category.comp_id (Obj := C) h
  map_comp g f := by funext h; exact (Category.assoc (Obj := C) h f g).symm
-- #endregion

end Cats
