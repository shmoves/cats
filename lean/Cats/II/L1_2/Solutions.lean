/-
Lecture II 1.2: SOLUTIONS.
-/
import Cats.II.L1_2.Defs
namespace Cats.II.L1_2.Solutions
open Cats Cats.II.L1_2 Cats.I.L2_1

universe u₁ v₁ u₂ v₂
variable {J : Type u₁} [Category.{u₁, v₁} J] {C : Type u₂} [Category.{u₂, v₂} C]

/-! ### Cones -/

-- #region triangles_iff
/-- A family of legs is natural exactly when every triangle commutes. -/
theorem triangles_iff {D : Functor J C} {c : C} (legs : (j : J) → (c ⟶ D.obj j)) :
    (∀ {i j : J} (k : i ⟶ j), D.map k ⊚ legs i = legs j ⊚ (Functor.const J c).map k) ↔
    (∀ {i j : J} (k : i ⟶ j), D.map k ⊚ legs i = legs j) := by
  constructor
  · intro h i j k
    exact (h k).trans (Category.comp_id _)
  · intro h i j k
    exact (h k).trans (Category.comp_id _).symm
-- #endregion

-- #region free_triangles
/-- The triangle of an identity always commutes... -/
theorem triangle_id {D : Functor J C} {c : C} (legs : (j : J) → (c ⟶ D.obj j)) (i : J) :
    D.map (𝟙 i) ⊚ legs i = legs i := by
  rw [D.map_id, Category.id_comp]

/-- ...and the triangle of a composite follows from the two triangles of its parts. -/
theorem triangle_comp {D : Functor J C} {c : C} (legs : (j : J) → (c ⟶ D.obj j)) {i j l : J}
    (f : i ⟶ j) (g : j ⟶ l) (hf : D.map f ⊚ legs i = legs j) (hg : D.map g ⊚ legs j = legs l) :
    D.map (g ⊚ f) ⊚ legs i = legs l := by
  rw [D.map_comp, Category.assoc, hf, hg]
-- #endregion

-- #region precomp_laws
/-- Composing the identity before every leg changes nothing... -/
theorem precomp_id {D : Functor J C} {c : C} (μ : Cone D c) : μ.precomp (𝟙 c) = μ :=
  NatTrans.ext fun _ => Category.comp_id _

/-- ...and doing it twice is the same as doing it once with the composite. -/
theorem precomp_comp {D : Functor J C} {c c' c'' : C} (μ : Cone D c) (f : c' ⟶ c) (g : c'' ⟶ c') :
    μ.precomp (f ⊚ g) = (μ.precomp f).precomp g :=
  NatTrans.ext fun _ => (Category.assoc _ _ _).symm
-- #endregion

/-! ### Limits -/

-- #region product_iff_limit
/-- The old definition and the new one agree. -/
theorem product_iff_limit {a b l : C} (p : l ⟶ a) (q : l ⟶ b) :
    IsProduct p q ↔ IsLimit (candidate p q) := by
  constructor
  · intro h
    constructor
    · intro c μ
      obtain ⟨m, h₁, h₂⟩ := h.factor (μ.app .one) (μ.app .two)
      exact ⟨m, NatTrans.ext fun
        | .one => h₁
        | .two => h₂⟩
    · intro c f g e
      exact h.unique f g (congrArg (fun ν => ν.app .one) e) (congrArg (fun ν => ν.app .two) e)
  · intro h
    constructor
    · intro c p' q'
      obtain ⟨m, e⟩ := h.factor (candidate p' q')
      exact ⟨m, congrArg (fun ν => ν.app .one) e, congrArg (fun ν => ν.app .two) e⟩
    · intro c m n h₁ h₂
      exact h.unique m n (NatTrans.ext fun
        | .one => h₁
        | .two => h₂)
-- #endregion

-- #region joint_mono
/-- The legs of a limit cone can be cancelled on the left, all together. -/
theorem joint_mono {D : Functor J C} {l : C} {π : Cone D l} (h : IsLimit π) {c : C}
    (f g : c ⟶ l) (same : ∀ j, leg π j ⊚ f = leg π j ⊚ g) : f = g :=
  h.unique f g (NatTrans.ext same)
-- #endregion

-- #region limit_unique
/-- Two limit cones over the same diagram have isomorphic apexes, and the isomorphism fits the legs. -/
theorem limit_unique {D : Functor J C} {l l' : C} {π : Cone D l} {π' : Cone D l'}
    (h : IsLimit π) (h' : IsLimit π') : ∃ m : l ⟶ l', π'.precomp m = π ∧ IsIso m := by
  obtain ⟨m, hm⟩ := h'.factor π
  obtain ⟨n, hn⟩ := h.factor π'
  refine ⟨m, hm, n, ?_, ?_⟩
  · apply h.unique
    calc π.precomp (n ⊚ m)
      _ = (π.precomp n).precomp m := NatTrans.ext fun _ => (Category.assoc _ _ _).symm
      _ = π := by rw [hn, hm]
      _ = π.precomp (𝟙 l) := (NatTrans.ext fun _ => Category.comp_id _).symm
  · apply h'.unique
    calc π'.precomp (m ⊚ n)
      _ = (π'.precomp m).precomp n := NatTrans.ext fun _ => (Category.assoc _ _ _).symm
      _ = π' := by rw [hm, hn]
      _ = π'.precomp (𝟙 l') := (NatTrans.ext fun _ => Category.comp_id _).symm
-- #endregion

-- #region terminal_iff_limit
/-- A limit cone is a terminal object of the category of cones. -/
theorem terminal_iff_limit {D : Functor J C} (t : ConeOver D) :
    IsTerminal t ↔ IsLimit t.legs := by
  constructor
  · intro h
    constructor
    · intro c μ
      obtain ⟨⟨a, _⟩, _⟩ := h ⟨c, μ⟩
      exact ⟨a.m, NatTrans.ext a.side⟩
    · intro c f g e
      -- both `f` and `g` are arrows of cones from the cone `t.legs.precomp g`
      let s : ConeOver D := ⟨c, t.legs.precomp g⟩
      let f' : ConeArrow s t := ⟨f, fun j => congrArg (fun ν => ν.app j) e⟩
      let g' : ConeArrow s t := ⟨g, fun _ => rfl⟩
      exact congrArg ConeArrow.m ((h s).2 f' g')
  · intro h s
    constructor
    · obtain ⟨m, e⟩ := h.factor s.legs
      exact ⟨⟨m, fun j => congrArg (fun ν => ν.app j) e⟩, trivial⟩
    · intro f g
      exact ConeArrow.ext (h.unique f.m g.m
        (NatTrans.ext fun j => (f.side j).trans (g.side j).symm))
-- #endregion

/-! ### Limits in particular places -/

-- #region families_limit
/-- In the category of types, the families that fit together are a limit. -/
theorem families_limit {J : Type} [Category.{0, 0} J] (D : Functor J Type) :
    IsLimit (familyCone D) where
  factor {X} μ := ⟨fun x => ⟨fun j => μ.app j x, fun k => congrFun (triangle μ k) x⟩, rfl⟩
  unique f g e := by
    funext x
    apply Family.ext
    intro j
    exact congrFun (congrArg (fun ν => ν.app j) e) x
-- #endregion

-- #region order_limit
/-- In an order, a limit is a greatest lower bound. -/
theorem order_limit {J : Type u₁} [Category.{u₁, v₁} J] {D : Functor J NatLe} {l : NatLe}
    (π : Cone D l) :
    IsLimit π ↔ ∀ c : NatLe, (∀ j, c.n ≤ (D.obj j).n) → c.n ≤ l.n := by
  constructor
  · intro h c below
    obtain ⟨m, _⟩ := h.factor (coneOfTriangles (c := c) (fun j => ⟨below j⟩)
      (fun _ => NatLe.one_arrow _ _))
    exact m.down
  · intro h
    exact ⟨fun {c} μ => ⟨⟨h c fun j => (μ.app j).down⟩, NatTrans.ext fun _ => NatLe.one_arrow _ _⟩,
      fun _ _ _ => NatLe.one_arrow _ _⟩
-- #endregion

-- #region initial_index
/-- If the index category has an initial object `i`, the diagram has a limit, and it is `D i`. -/
theorem initial_index {D : Functor J C} {i : J} (h : Initial i) :
    ∃ π : Cone D (D.obj i), IsLimit π := by
  let π : Cone D (D.obj i) := coneOfTriangles (fun j => D.map (h.to j)) (by
    intro j l k
    rw [← D.map_comp, h.only (k ⊚ h.to j)])
  -- the leg at `i` itself is the identity
  have at_i : D.map (h.to i) = 𝟙 (D.obj i) := by rw [← h.only (𝟙 i), D.map_id]
  refine ⟨π, fun {c} μ => ⟨μ.app i, NatTrans.ext fun j => triangle μ (h.to j)⟩, ?_⟩
  intro c f g e
  have e' : D.map (h.to i) ⊚ f = D.map (h.to i) ⊚ g := congrArg (fun ν => leg ν i) e
  rwa [at_i, Category.id_comp, Category.id_comp] at e'
-- #endregion

end Cats.II.L1_2.Solutions
