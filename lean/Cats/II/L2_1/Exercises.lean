/-
Lecture II 2.1: EXERCISES. Replace each `sorry` with a proof or a definition.

From `Cats/Limits.lean`, for `D : Functor J C`:
  `Cone D c`          the cones over `D` with apex `c`; `μ.app j : c ⟶ D.obj j` is a leg
  `μ.precomp f`       the cone with legs `μ.app j ⊚ f`
From `Cats/NatTrans.lean`: `NatTrans.ext h` proves `α = β` from `h : ∀ j, α.app j = β.app j`.

Useful: `rw [h]`, `funext x`, `h₁.trans h₂`, `h.symm`, and `show t`, which restates the goal as `t` if both compute to the same thing.
-/
import Cats.II.L2_1.Defs
namespace Cats.II.L2_1.Exercises
open Cats Cats.II.L2_1 Cats.I.L2_1

universe u u₁ v₁ u₂ v₂

/-! ### Two kinds of triangle -/

-- #region wall_moves
/-- If a wall of the old cone commutes, so does the wall of the new one. -/
theorem wall_moves {C : Type u₁} [Category.{u₁, v₁} C] {c' c x y : C}
    (μx : c ⟶ x) (μy : c ⟶ y) (d : x ⟶ y) (f : c' ⟶ c) (wall : d ⊚ μx = μy) :
    d ⊚ (μx ⊚ f) = μy ⊚ f := sorry
-- #endregion

/-! ### The two functors -/

-- #region epi_iff
/-- "Epi" is a statement about the functors `C(-, b)`: all their functions on `f` are injective. -/
theorem epi_iff {C : Type u} [Category.{u, 0} C] {c' c : C} (f : c' ⟶ c) :
    Epi f ↔ ∀ b : C, Injective ((homTo b).map (A := ⟨c⟩) (B := ⟨c'⟩) f) := sorry
-- #endregion

section
variable {J : Type u₁} [Category.{u₁, v₁} J] {C : Type u₂} [Category.{u₂, v₂} C]

-- #region precomp_eq_vcomp
/-- Composing before every component is vertical composition with `Δ f`. -/
theorem precomp_eq_vcomp {D : Functor J C} {c' c : C} (μ : Cone D c) (f : c' ⟶ c) :
    μ.precomp f = NatTrans.vcomp μ ((delta J).map f) := sorry
-- #endregion
end

-- #region cones_is_hom
/-- The functor of cones is a hom-functor of `[J, C]`, used on `Δ`. -/
theorem cones_is_hom {J : Type} [Category.{0, 0} J] {C : Type u} [Category.{u, 0} C]
    (D : Functor J C) :
    (cones D).obj = ((homTo D).comp (opF (delta J))).obj ∧
    ∀ {x y : Op C} (f : x ⟶ y) (μ : Cone D x.unop),
      (cones D).map f μ = ((homTo D).comp (opF (delta J))).map f μ := sorry
-- #endregion

-- #region delta_connected
/-- Over the shape `i → k ← j`, every transformation between constant functors is one arrow. -/
theorem delta_connected {C : Type u₂} [Category.{u₂, v₂} C] {c' c : C}
    (α : NatTrans (Functor.const Shape c') (Functor.const Shape c)) :
    ∃ f : c' ⟶ c, α = (delta Shape).map f := sorry
-- #endregion

/-! ### The correspondence -/

section
variable {J : Type u₁} [Category.{u₁, v₁} J] {C : Type u₂} [Category.{u₂, v₂} C]

-- #region from_identity
/-- The limit cone itself corresponds to the identity. -/
theorem from_identity {D : Functor J C} {l : C} (π : Cone D l) : toCone π l (𝟙 l) = π := sorry
-- #endregion

-- #region change_diagram
/-- Changing the diagram along `β` and changing the apex along `f` can be done in either order. -/
theorem change_diagram {D E : Functor J C} {c' c : C} (β : NatTrans D E) (μ : Cone D c)
    (f : c' ⟶ c) :
    Cone.precomp (NatTrans.vcomp β μ) f = NatTrans.vcomp β (μ.precomp f) := sorry
-- #endregion
end

-- #region record
/-- A function into the matching pairs, seen as two functions with a guarantee. -/
def Checked (c : Type) : Type :=
  { p : (c → Person) × (c → Shop) // ∀ x, livesIn (p.1 x) = isIn (p.2 x) }

def split {c : Type} (u : c → Match) : Checked c := sorry

def join {c : Type} (p : Checked c) : c → Match := sorry

theorem join_split {c : Type} (u : c → Match) : join (split u) = u := sorry

theorem split_join {c : Type} (p : Checked c) : split (join p) = p := sorry
-- #endregion

end Cats.II.L2_1.Exercises
