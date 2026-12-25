/-
Lecture II 1.2: EXERCISES. Replace each `sorry` with a proof.

From `Cats/Limits.lean`, for a diagram `D : Functor J C`:
  `Cone D c`                  the cones over `D` with apex `c`; `μ.app j` is its component at `j`
  `μ.precomp f`               the cone `μ` with the arrow `f` composed before every leg
  `IsLimit π`                 has two parts, `factor` (existence) and `unique` (uniqueness)

Useful here:
  `NatTrans.ext h`            two cones are equal if `h j` shows that their legs at `j` are equal
  `congrArg (fun ν => ν.app j) e`   the other way: from equal cones to equal legs
  `leg μ j`                   the same arrow as `μ.app j`, with its type written as `c ⟶ D.obj j`
  `triangle μ k`              `D.map k ⊚ leg μ i = leg μ j`, for `k : i ⟶ j`
-/
import Cats.II.L1_2.Defs
namespace Cats.II.L1_2.Exercises
open Cats Cats.II.L1_2 Cats.I.L2_1

universe u₁ v₁ u₂ v₂
variable {J : Type u₁} [Category.{u₁, v₁} J] {C : Type u₂} [Category.{u₂, v₂} C]

/-! ### Cones -/

-- #region triangles_iff
/-- A family of legs is natural exactly when every triangle commutes. -/
theorem triangles_iff {D : Functor J C} {c : C} (legs : (j : J) → (c ⟶ D.obj j)) :
    (∀ {i j : J} (k : i ⟶ j), D.map k ⊚ legs i = legs j ⊚ (Functor.const J c).map k) ↔
    (∀ {i j : J} (k : i ⟶ j), D.map k ⊚ legs i = legs j) := sorry
-- #endregion

-- #region free_triangles
/-- The triangle of an identity always commutes... -/
theorem triangle_id {D : Functor J C} {c : C} (legs : (j : J) → (c ⟶ D.obj j)) (i : J) :
    D.map (𝟙 i) ⊚ legs i = legs i := sorry

/-- ...and the triangle of a composite follows from the two triangles of its parts. -/
theorem triangle_comp {D : Functor J C} {c : C} (legs : (j : J) → (c ⟶ D.obj j)) {i j l : J}
    (f : i ⟶ j) (g : j ⟶ l) (hf : D.map f ⊚ legs i = legs j) (hg : D.map g ⊚ legs j = legs l) :
    D.map (g ⊚ f) ⊚ legs i = legs l := sorry
-- #endregion

-- #region precomp_laws
/-- Composing the identity before every leg changes nothing... -/
theorem precomp_id {D : Functor J C} {c : C} (μ : Cone D c) : μ.precomp (𝟙 c) = μ := sorry

/-- ...and doing it twice is the same as doing it once with the composite. -/
theorem precomp_comp {D : Functor J C} {c c' c'' : C} (μ : Cone D c) (f : c' ⟶ c) (g : c'' ⟶ c') :
    μ.precomp (f ⊚ g) = (μ.precomp f).precomp g := sorry
-- #endregion

/-! ### Limits -/

-- #region product_iff_limit
/-- The old definition and the new one agree. -/
theorem product_iff_limit {a b l : C} (p : l ⟶ a) (q : l ⟶ b) :
    IsProduct p q ↔ IsLimit (candidate p q) := sorry
-- #endregion

-- #region joint_mono
/-- The legs of a limit cone can be cancelled on the left, all together. -/
theorem joint_mono {D : Functor J C} {l : C} {π : Cone D l} (h : IsLimit π) {c : C}
    (f g : c ⟶ l) (same : ∀ j, leg π j ⊚ f = leg π j ⊚ g) : f = g := sorry
-- #endregion

-- #region limit_unique
/-- Two limit cones over the same diagram have isomorphic apexes, and the isomorphism fits the legs. -/
theorem limit_unique {D : Functor J C} {l l' : C} {π : Cone D l} {π' : Cone D l'}
    (h : IsLimit π) (h' : IsLimit π') : ∃ m : l ⟶ l', π'.precomp m = π ∧ IsIso m := sorry
-- #endregion

-- #region terminal_iff_limit
/-- A limit cone is a terminal object of the category of cones. -/
theorem terminal_iff_limit {D : Functor J C} (t : ConeOver D) :
    IsTerminal t ↔ IsLimit t.legs := sorry
-- #endregion

/-! ### Limits in particular places -/

-- #region families_limit
/-- In the category of types, the families that fit together are a limit. -/
theorem families_limit {J : Type} [Category.{0, 0} J] (D : Functor J Type) :
    IsLimit (familyCone D) := sorry
-- #endregion

-- #region order_limit
/-- In an order, a limit is a greatest lower bound. -/
theorem order_limit {J : Type u₁} [Category.{u₁, v₁} J] {D : Functor J NatLe} {l : NatLe}
    (π : Cone D l) :
    IsLimit π ↔ ∀ c : NatLe, (∀ j, c.n ≤ (D.obj j).n) → c.n ≤ l.n := sorry
-- #endregion

-- #region initial_index
/-- If the index category has an initial object `i`, the diagram has a limit, and it is `D i`. -/
theorem initial_index {D : Functor J C} {i : J} (h : Initial i) :
    ∃ π : Cone D (D.obj i), IsLimit π := sorry
-- #endregion

end Cats.II.L1_2.Exercises
