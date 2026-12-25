/-
Lecture II 2.1: SOLUTIONS.
-/
import Cats.II.L2_1.Defs
namespace Cats.II.L2_1.Solutions
open Cats Cats.II.L2_1 Cats.I.L2_1

universe u u₁ v₁ u₂ v₂

/-! ### Two kinds of triangle -/

-- #region wall_moves
/-- If a wall of the old cone commutes, so does the wall of the new one. -/
theorem wall_moves {C : Type u₁} [Category.{u₁, v₁} C] {c' c x y : C}
    (μx : c ⟶ x) (μy : c ⟶ y) (d : x ⟶ y) (f : c' ⟶ c) (wall : d ⊚ μx = μy) :
    d ⊚ (μx ⊚ f) = μy ⊚ f :=
  (Category.assoc d μx f).symm.trans (congrArg (· ⊚ f) wall)
-- #endregion

/-! ### The two functors -/

-- #region epi_iff
/-- "Epi" is a statement about the functors `C(-, b)`: all their functions on `f` are injective. -/
theorem epi_iff {C : Type u} [Category.{u, 0} C] {c' c : C} (f : c' ⟶ c) :
    Epi f ↔ ∀ b : C, Injective ((homTo b).map (A := ⟨c⟩) (B := ⟨c'⟩) f) := by
  constructor
  · intro epi b u u' h
    exact epi b u u' h
  · intro inj b u u' h
    exact inj b u u' h
-- #endregion

section
variable {J : Type u₁} [Category.{u₁, v₁} J] {C : Type u₂} [Category.{u₂, v₂} C]

-- #region precomp_eq_vcomp
/-- Composing before every component is vertical composition with `Δ f`. -/
theorem precomp_eq_vcomp {D : Functor J C} {c' c : C} (μ : Cone D c) (f : c' ⟶ c) :
    μ.precomp f = NatTrans.vcomp μ ((delta J).map f) :=
  NatTrans.ext fun _ => rfl
-- #endregion
end

-- #region cones_is_hom
/-- The functor of cones is a hom-functor of `[J, C]`, used on `Δ`. -/
theorem cones_is_hom {J : Type} [Category.{0, 0} J] {C : Type u} [Category.{u, 0} C]
    (D : Functor J C) :
    (cones D).obj = ((homTo D).comp (opF (delta J))).obj ∧
    ∀ {x y : Op C} (f : x ⟶ y) (μ : Cone D x.unop),
      (cones D).map f μ = ((homTo D).comp (opF (delta J))).map f μ :=
  ⟨rfl, fun _ _ => rfl⟩
-- #endregion

-- #region delta_connected
/-- Over the shape `i → k ← j`, every transformation between constant functors is one arrow. -/
theorem delta_connected {C : Type u₂} [Category.{u₂, v₂} C] {c' c : C}
    (α : NatTrans (Functor.const Shape c') (Functor.const Shape c)) :
    ∃ f : c' ⟶ c, α = (delta Shape).map f := by
  have legA : 𝟙 c ⊚ α.app .i = α.app .k ⊚ 𝟙 c' := α.naturality .a
  have legB : 𝟙 c ⊚ α.app .j = α.app .k ⊚ 𝟙 c' := α.naturality .b
  refine ⟨α.app .k, NatTrans.ext fun n => ?_⟩
  cases n
  · exact (Category.id_comp _).symm.trans (legA.trans (Category.comp_id _))
  · exact (Category.id_comp _).symm.trans (legB.trans (Category.comp_id _))
  · rfl
-- #endregion

/-! ### The correspondence -/

section
variable {J : Type u₁} [Category.{u₁, v₁} J] {C : Type u₂} [Category.{u₂, v₂} C]

-- #region from_identity
/-- The limit cone itself corresponds to the identity. -/
theorem from_identity {D : Functor J C} {l : C} (π : Cone D l) : toCone π l (𝟙 l) = π :=
  NatTrans.ext fun j => Category.comp_id (π.app j)
-- #endregion

-- #region change_diagram
/-- Changing the diagram along `β` and changing the apex along `f` can be done in either order. -/
theorem change_diagram {D E : Functor J C} {c' c : C} (β : NatTrans D E) (μ : Cone D c)
    (f : c' ⟶ c) :
    Cone.precomp (NatTrans.vcomp β μ) f = NatTrans.vcomp β (μ.precomp f) :=
  NatTrans.ext fun j => Category.assoc (β.app j) (μ.app j) f
-- #endregion
end

-- #region record
/-- A function into the matching pairs, seen as two functions with a guarantee. -/
def Checked (c : Type) : Type :=
  { p : (c → Person) × (c → Shop) // ∀ x, livesIn (p.1 x) = isIn (p.2 x) }

def split {c : Type} (u : c → Match) : Checked c :=
  ⟨(fun x => (u x).val.1, fun x => (u x).val.2), fun x => (u x).property⟩

def join {c : Type} (p : Checked c) : c → Match :=
  fun x => ⟨(p.val.1 x, p.val.2 x), p.property x⟩

theorem join_split {c : Type} (u : c → Match) : join (split u) = u := rfl

theorem split_join {c : Type} (p : Checked c) : split (join p) = p := rfl
-- #endregion

end Cats.II.L2_1.Solutions
