/-
Lecture II 1.2: Limits. Definitions used by the exercises.
`Functor.const`, `Cone`, `Cone.precomp` and `IsLimit` are in `Cats/Limits.lean`.
-/
import Cats.Limits
import Cats.I.L2_1.Defs
namespace Cats.II.L1_2
open Cats Cats.I.L2_1

universe u₁ v₁ u₂ v₂

/-! ## The product, seen as a pattern -/

section
variable {C : Type u₂} [Category.{u₂, v₂} C]

-- #region two
/-- The index category with two objects. Its only arrows are the identities. -/
inductive Pts where
  | one | two

instance : Category Pts where
  Hom i j := PLift (i = j)
  id _ := ⟨rfl⟩
  comp g f := ⟨f.down.trans g.down⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl
-- #endregion

-- #region choose
/-- The object part: `one` goes to `a`, `two` goes to `b`. -/
def Pts.pick (a b : C) : Pts → C
  | .one => a
  | .two => b

/-- Choosing two objects is a functor. An arrow `i ⟶ j` of `Pts` is a proof of `i = j`,
so we may assume that it is an identity. -/
def choose (a b : C) : Functor Pts C where
  obj := Pts.pick a b
  map {i j} k := match i, j, k with | i, _, ⟨rfl⟩ => 𝟙 (Pts.pick a b i)
  map_id _ := rfl
  map_comp {i j l} g f := by
    obtain ⟨rfl⟩ := f; obtain ⟨rfl⟩ := g
    exact (Category.id_comp _).symm
-- #endregion

-- #region candidate
/-- A candidate for the product, two arrows `p` and `q` out of `c`, is a cone. -/
def candidate {a b c : C} (p : c ⟶ a) (q : c ⟶ b) : Cone (choose a b) c where
  app
    | .one => p
    | .two => q
  naturality {i j} k := by
    obtain ⟨rfl⟩ := k
    exact (Category.id_comp _).trans (Category.comp_id _).symm
-- #endregion

-- #region product
/-- The product as in Lecture I 4.2: every candidate factorises through `(l, p, q)` exactly once. -/
structure IsProduct {a b l : C} (p : l ⟶ a) (q : l ⟶ b) : Prop where
  factor : ∀ {c : C} (p' : c ⟶ a) (q' : c ⟶ b), ∃ m : c ⟶ l, p ⊚ m = p' ∧ q ⊚ m = q'
  unique : ∀ {c : C} (m n : c ⟶ l), p ⊚ m = p ⊚ n → q ⊚ m = q ⊚ n → m = n
-- #endregion
end

/-! ## Cones over any diagram -/

section
variable {J : Type u₁} [Category.{u₁, v₁} J] {C : Type u₂} [Category.{u₂, v₂} C]

-- #region triangle
/-- The leg of a cone at `j`: the component there, read as an arrow out of the apex `c`. -/
def leg {D : Functor J C} {c : C} (μ : Cone D c) (j : J) : c ⟶ D.obj j := μ.app j

/-- The naturality square of a cone, with its identity side removed. -/
theorem triangle {D : Functor J C} {c : C} (μ : Cone D c) {i j : J} (k : i ⟶ j) :
    D.map k ⊚ leg μ i = leg μ j :=
  calc D.map k ⊚ leg μ i
    _ = leg μ j ⊚ 𝟙 c := μ.naturality k
    _ = leg μ j       := Category.comp_id _
-- #endregion

-- #region of-triangles
/-- The other direction: legs whose triangles commute are a natural transformation. -/
def coneOfTriangles {D : Functor J C} {c : C} (legs : (j : J) → (c ⟶ D.obj j))
    (tri : ∀ {i j : J} (k : i ⟶ j), D.map k ⊚ legs i = legs j) : Cone D c where
  app := legs
  naturality k := (tri k).trans (Category.comp_id _).symm
-- #endregion

/-! ## The category of cones -/

-- #region cone-category
/-- A cone together with its apex. These are the objects of a new category. -/
structure ConeOver (D : Functor J C) where
  apex : C
  legs : Cone D apex

/-- An arrow of cones: an arrow `m` between the apexes that makes all side triangles commute. -/
structure ConeArrow {D : Functor J C} (s t : ConeOver D) where
  m    : s.apex ⟶ t.apex
  side : ∀ j, leg t.legs j ⊚ m = leg s.legs j

theorem ConeArrow.ext {D : Functor J C} {s t : ConeOver D} {f g : ConeArrow s t}
    (h : f.m = g.m) : f = g := by
  cases f; cases g; cases h; rfl

instance coneCategory (D : Functor J C) : Category (ConeOver D) where
  Hom := ConeArrow
  id s := ⟨𝟙 s.apex, fun _ => Category.comp_id _⟩
  comp g f := ⟨g.m ⊚ f.m, fun j => by rw [← Category.assoc, g.side j, f.side j]⟩
  id_comp _ := ConeArrow.ext (Category.id_comp _)
  comp_id _ := ConeArrow.ext (Category.comp_id _)
  assoc _ _ _ := ConeArrow.ext (Category.assoc _ _ _)
-- #endregion

-- #region terminal
/-- Terminal (Lecture I 4.1): from every object there is exactly one arrow to `t`. -/
def IsTerminal {K : Type u₂} [Category.{u₂, v₂} K] (t : K) : Prop :=
  ∀ s : K, (∃ _ : s ⟶ t, True) ∧ ∀ f g : s ⟶ t, f = g
-- #endregion

-- #region initial
/-- Initial: from `i` there is exactly one arrow to every object. -/
structure Initial (i : J) where
  to : (j : J) → (i ⟶ j)
  only : ∀ {j : J} (f : i ⟶ j), f = to j
-- #endregion
end

/-! ## Limits of sets -/

section
variable {J : Type} [Category.{0, 0} J]

-- #region families
/-- One element of `D j` for each `j`, such that the functions of the diagram
send the chosen elements to each other. -/
structure Family (D : Functor J Type) where
  val : (j : J) → D.obj j
  fits : ∀ {i j : J} (k : i ⟶ j), D.map k (val i) = val j

/-- Two families with the same elements are equal. -/
theorem Family.ext {D : Functor J Type} {x y : Family D} (h : ∀ j, x.val j = y.val j) : x = y := by
  cases x; cases y
  congr
  funext j
  exact h j

/-- The leg at `j` reads off the element at `j`. -/
def familyCone (D : Functor J Type) : Cone D (Family D) where
  app j := fun x => x.val j
  naturality k := by funext x; exact x.fits k
-- #endregion
end

/-! ## An order -/

-- #region order
/-- The natural numbers as objects... -/
structure NatLe where
  n : Nat

/-- ...with one arrow `a ⟶ b` if `a ≤ b`, and none otherwise. -/
instance : Category NatLe where
  Hom a b := PLift (a.n ≤ b.n)
  id a := ⟨Nat.le_refl a.n⟩
  comp g f := ⟨Nat.le_trans f.down g.down⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- Two arrows with the same ends are equal: both are proofs of the same statement. -/
theorem NatLe.one_arrow {a b : NatLe} (f g : a ⟶ b) : f = g :=
  match f, g with | ⟨_⟩, ⟨_⟩ => rfl
-- #endregion

end Cats.II.L1_2
