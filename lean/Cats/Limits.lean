/-
Cones and limits, shared by part II.
-/
import Cats.NatTrans
namespace Cats

universe u₁ v₁ u₂ v₂

variable {J : Type u₁} [Category.{u₁, v₁} J] {C : Type u₂} [Category.{u₂, v₂} C]

-- #region const
/-- The constant functor: every object goes to `c`, every arrow to the identity on `c`. -/
def Functor.const (J : Type u₁) [Category.{u₁, v₁} J] (c : C) : Functor J C where
  obj _ := c
  map _ := 𝟙 c
  map_id _ := rfl
  map_comp _ _ := (Category.id_comp (𝟙 c)).symm
-- #endregion

-- #region cone
/-- A cone over the diagram `D` with apex `c` is a natural transformation from the constant functor. -/
abbrev Cone (D : Functor J C) (c : C) := NatTrans (Functor.const J c) D
-- #endregion

-- #region cone-precomp
/-- An arrow into the apex turns a cone into a cone with a new apex. -/
def Cone.precomp {D : Functor J C} {c c' : C} (μ : Cone D c) (f : c' ⟶ c) : Cone D c' where
  app j := μ.app j ⊚ f
  naturality {i j} k :=
    let p (i : J) : c ⟶ D.obj i := μ.app i
    calc D.map k ⊚ (p i ⊚ f)
      _ = (D.map k ⊚ p i) ⊚ f := (Category.assoc _ _ _).symm
      _ = p j ⊚ f := congrArg (· ⊚ f) ((μ.naturality k).trans (Category.comp_id _))
      _ = (p j ⊚ f) ⊚ 𝟙 c' := (Category.comp_id _).symm
-- #endregion

-- #region is-limit
/-- `π` is a limit cone: every cone is `π` with exactly one arrow composed before it. -/
structure IsLimit {D : Functor J C} {l : C} (π : Cone D l) : Prop where
  factor : ∀ {c : C} (μ : Cone D c), ∃ f : c ⟶ l, π.precomp f = μ
  unique : ∀ {c : C} (f g : c ⟶ l), π.precomp f = π.precomp g → f = g
-- #endregion

end Cats
