/-
Lecture II 2.2: SOLUTIONS. Spoilers! Work in `Exercises.lean` first.
-/
import Cats.II.L2_2.Defs
namespace Cats.II.L2_2.Solutions
open Cats Cats.I.L2_1 Cats.II.L2_2

universe u v
variable {J : Type} [Category.{0, v} J] {C : Type u} [Category.{u, 0} C]

-- #region mediator_natural
/-- Write `⟨μ⟩` for the arrow that the limit gives for a cone `μ`. Then `⟨μ after f⟩ = ⟨μ⟩ ⊚ f`. -/
theorem mediator_natural {D : Functor J C} {l c c' : C} {π : Cone D l} (h : IsLimit π)
    (μ : Cone D c) (f : c' ⟶ c) (m : c ⟶ l) (n : c' ⟶ l)
    (hm : π.precomp m = μ) (hn : π.precomp n = μ.precomp f) : n = m ⊚ f := by
  apply h.unique
  calc π.precomp n
      = μ.precomp f                 := hn
    _ = (π.precomp m).precomp f     := by rw [hm]
    _ = π.precomp (m ⊚ f)           := (square_at π m f).symm
-- #endregion

-- #region agree_at_id
/-- Two natural families that agree on one element agree everywhere. -/
theorem agree_at_id {D : Functor J C} {l : C} (α β : NatTrans (homTo l) (conesOver D))
    (h : α.app ⟨l⟩ (𝟙 l) = β.app ⟨l⟩ (𝟙 l)) {c : C} (u : c ⟶ l) :
    α.app ⟨c⟩ u = β.app ⟨c⟩ u := by
  rw [natural_form α u, natural_form β u, h]
-- #endregion

-- #region limit_of_natural
/-- A natural bijection makes `l` a limit. The limit cone is what `α` makes of the identity. -/
theorem limit_of_natural {D : Functor J C} {l : C} (α : NatTrans (homTo l) (conesOver D))
    (inj : ∀ c : C, Injective (α.app ⟨c⟩)) (surj : ∀ c : C, Surjective (α.app ⟨c⟩)) :
    IsLimit (α.app ⟨l⟩ (𝟙 l)) where
  factor {c} μ := by
    obtain ⟨u, hu⟩ := surj c μ                 -- α_c hits μ ...
    exact ⟨u, (natural_form α u).symm.trans hu⟩ -- ... and α_c is "compose with the cone"
  unique {c} f g h := by
    apply inj c
    rw [natural_form α f, natural_form α g, h]
-- #endregion

-- #region pairs
/-- The two components of a cone, as a natural family. -/
def conesToPairs (A B : C) : NatTrans (conesOver (pairDiagram A B)) (pairsInto A B) where
  app _ := fun (μ : Cone (pairDiagram A B) _) => (μ.app .i, μ.app .j)
  naturality f := by
    rfl

/-- Taking a pair apart after making a cone of it changes nothing. -/
theorem pair_back {A B c : C} (h : (c ⟶ A) × (c ⟶ B)) :
    (conesToPairs A B).app ⟨c⟩ (pairCone h.1 h.2) = h := by
  rfl

/-- And the other way round. -/
theorem cone_back {A B c : C} (μ : Cone (pairDiagram A B) c) :
    pairCone (μ.app .i) (μ.app .j) = μ := by
  apply NatTrans.ext
  intro x
  cases x <;> rfl
-- #endregion

-- #region terminal_limit
/-- The limit of the empty diagram is a terminal object. -/
theorem terminal_limit (t : C) :
    IsLimit (emptyCone t) ↔ ∀ c : C, ∃ f : c ⟶ t, ∀ g : c ⟶ t, g = f := by
  -- two cones over the empty diagram with the same apex are equal: there is nothing to compare
  have same : ∀ {c : C} (μ ν : Cone (emptyDiagram C) c), μ = ν :=
    fun _ _ => NatTrans.ext fun x => x.elim
  constructor
  · intro h c
    obtain ⟨f, _⟩ := h.factor (emptyCone c)
    exact ⟨f, fun g => h.unique g f (same _ _)⟩
  · intro h
    constructor
    · intro c μ
      obtain ⟨f, _⟩ := h c
      exact ⟨f, same _ _⟩
    · intro c f g _
      obtain ⟨k, only⟩ := h c
      exact (only f).trans (only g).symm
-- #endregion

-- #region between_homs
/-- A natural family between arrows into `l` and arrows into `l'` is composition with one arrow. -/
theorem between_homs {l l' : C} (γ : NatTrans (homTo l) (homTo l')) {c : C} (u : c ⟶ l) :
    γ.app ⟨c⟩ u = Category.comp (Obj := C) (γ.app ⟨l⟩ (𝟙 l)) u := by
  have sq : Category.comp (Obj := C) (γ.app ⟨l⟩ (𝟙 l)) u = γ.app ⟨c⟩ (𝟙 l ⊚ u) :=
    congrFun (γ.naturality (A := ⟨l⟩) (B := ⟨c⟩) u) (𝟙 l)
  rw [Category.id_comp] at sq
  exact sq.symm
-- #endregion

-- #region jointly_mono
/-- One mono among the projections is enough. -/
theorem one_mono_enough {D : Functor J C} {l : C} (π : Cone D l) (i : J)
    (hi : Mono (Obj := C) (A := l) (π.app i)) : JointlyMono π := by
  intro c m₁ m₂ same
  exact hi c m₁ m₂ (same i)

/-- The wall of `k`, without the identity that Lean's square contains. -/
theorem wall {D : Functor J C} {l : C} (π : Cone D l) {i j : J} (k : i ⟶ j) :
    Category.comp (A := l) (D.map k) (π.app i) = π.app j :=
  (π.naturality k).trans (Category.comp_id (Obj := C) (A := l) (π.app j))

/-- If the later projection is mono, so is the earlier one. -/
theorem earlier_mono {D : Functor J C} {l : C} (π : Cone D l) {i j : J} (k : i ⟶ j)
    (hj : Mono (Obj := C) (A := l) (π.app j)) : Mono (Obj := C) (A := l) (π.app i) := by
  intro c m₁ m₂ h
  apply hj
  let p (x : J) : l ⟶ D.obj x := π.app x      -- the projections, as arrows out of l
  have w : D.map k ⊚ p i = p j := wall π k
  calc p j ⊚ m₁
      = (D.map k ⊚ p i) ⊚ m₁    := congrArg (· ⊚ m₁) w.symm
    _ = D.map k ⊚ (p i ⊚ m₁)    := Category.assoc _ _ _
    _ = D.map k ⊚ (p i ⊚ m₂)    := congrArg (D.map k ⊚ ·) h
    _ = (D.map k ⊚ p i) ⊚ m₂    := (Category.assoc _ _ _).symm
    _ = p j ⊚ m₂                := congrArg (· ⊚ m₂) w
-- #endregion

end Cats.II.L2_2.Solutions
