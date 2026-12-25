/-
Lecture II 5.2: SOLUTIONS. Try `Exercises.lean` first.
-/
import Cats.II.L5_2.Defs
namespace Cats.II.L5_2.Solutions
open Cats Cats.II.L5_2

universe u₁ v₁ u₂ v₂ u₃ v₃

variable {C : Type u₁} [Category.{u₁, v₁} C] {D : Type u₂} [Category.{u₂, v₂} D]
  {E : Type u₃} [Category.{u₃, v₃} E]

/-! ### Orders -/

-- #region galois
theorem ask_more (l r : Nat → Nat) (h : Galois l r) (d : Nat) : d ≤ r (l d) :=
  (h d (l d)).mp (Nat.le_refl _)

theorem spend_less (l r : Nat → Nat) (h : Galois l r) (c : Nat) : l (r c) ≤ c :=
  (h (r c) c).mpr (Nat.le_refl _)

theorem l_monotone (l r : Nat → Nat) (h : Galois l r) {d d' : Nat} (k : d ≤ d') : l d ≤ l d' :=
  (h d (l d')).mpr (Nat.le_trans k (ask_more l r h d'))

theorem l_r_l (l r : Nat → Nat) (h : Galois l r) (d : Nat) : l (r (l d)) = l d :=
  Nat.le_antisymm (spend_less l r h (l d)) (l_monotone l r h (ask_more l r h d))
-- #endregion

-- #region order-unique
theorem order_unique (l r r' : Nat → Nat) (h : Galois l r) (h' : Galois l r') (c : Nat) :
    r c = r' c :=
  Nat.le_antisymm
    ((h' (r c) c).mp ((h (r c) c).mpr (Nat.le_refl _)))
    ((h (r' c) c).mp ((h' (r' c) c).mpr (Nat.le_refl _)))
-- #endregion

/-! ### Unit and counit -/

-- #region truth-adjunction
def truthAdj : Adjunction inhabited asType where
  unit := {
    app := fun _ a => ⟨⟨a⟩⟩
    naturality := fun _ => rfl }
  counit := {
    app := fun _ => ⟨fun ⟨x⟩ => x.down⟩
    naturality := fun _ => rfl }
  triangle_left _ := rfl
  triangle_right _ := rfl
-- #endregion

-- #region no-way-back
/-- There is no family of functions back, natural or not. -/
theorem no_way_back (f : (A : Type) → Option A → A) : False :=
  (f Empty none).elim

/-- On the other side there is a natural family back. It forgets everything. -/
def allNone : NatTrans (Functor.id Pointed) (addDefault.comp dropDefault) where
  app _ := ⟨fun _ => none, rfl⟩
  naturality _ := rfl

theorem allNone_loses :
    ∃ (X : Pointed) (x : X.carrier), (optionAdj.counit.app X).fn ((allNone.app X).fn x) ≠ x :=
  ⟨⟨Bool, false⟩, true, by show false ≠ true; decide⟩
-- #endregion

-- #region button
/-- Pressing in both places works as well as pressing in none. -/
def pressed : Adjunction (Functor.id Button) (Functor.id Button) where
  unit   := { app := fun _ => true, naturality := fun f => by cases f <;> rfl }
  counit := { app := fun _ => true, naturality := fun f => by cases f <;> rfl }
  triangle_left _ := rfl
  triangle_right _ := rfl

/-- Pressing in exactly one place never works. -/
theorem matched (A : Adjunction (Functor.id Button) (Functor.id Button)) :
    A.counit.app .it = A.unit.app .it := by
  have equal : ∀ a b : Bool, (a ^^ b) = false → a = b := by decide
  exact equal _ _ (A.triangle_left .it)
-- #endregion

-- #region counit-determined
/-- Two adjunctions between the same functors with equal units have equal counits. -/
theorem counit_determined {L : Functor D C} {R : Functor C D} (A B : Adjunction L R)
    (h : ∀ d, eta A d = eta B d) (c : C) : eps A c = eps B c :=
  calc eps A c
      = eps B c ⊚ L.map (R.map (eps A c) ⊚ eta B (R.obj c))   := (there_and_back B (eps A c)).symm
    _ = eps B c ⊚ L.map (R.map (eps A c) ⊚ eta A (R.obj c))   := by rw [h]
    _ = eps B c ⊚ L.map (𝟙 (R.obj c))                         := by rw [triangle_R]
    _ = eps B c                                               := by rw [L.map_id, Category.comp_id]
-- #endregion

/-! ### Hom-sets -/

-- #region psi-natural
theorem psi_target {L : Functor D C} {R : Functor C D} (H : HomAdjunction L R)
    {d : D} {c c' : C} (h : c ⟶ c') (g : d ⟶ R.obj c) : H.ψ (R.map h ⊚ g) = h ⊚ H.ψ g :=
  calc H.ψ (R.map h ⊚ g)
      = H.ψ (R.map h ⊚ H.φ (H.ψ g))  := by rw [H.φ_ψ]
    _ = H.ψ (H.φ (h ⊚ H.ψ g))        := by rw [H.target]
    _ = h ⊚ H.ψ g                    := H.ψ_φ _

theorem psi_source {L : Functor D C} {R : Functor C D} (H : HomAdjunction L R)
    {d d' : D} {c : C} (g : d ⟶ R.obj c) (k : d' ⟶ d) : H.ψ (g ⊚ k) = H.ψ g ⊚ L.map k :=
  calc H.ψ (g ⊚ k)
      = H.ψ (H.φ (H.ψ g) ⊚ k)        := by rw [H.φ_ψ]
    _ = H.ψ (H.φ (H.ψ g ⊚ L.map k))  := by rw [H.source]
    _ = H.ψ g ⊚ L.map k              := H.ψ_φ _

/-- The square of the counit `ψ (𝟙 (R c))`. -/
theorem counit_square {L : Functor D C} {R : Functor C D} (H : HomAdjunction L R)
    {c c' : C} (h : c ⟶ c') :
    h ⊚ H.ψ (𝟙 (R.obj c)) = H.ψ (𝟙 (R.obj c')) ⊚ L.map (R.map h) :=
  calc h ⊚ H.ψ (𝟙 (R.obj c))
      = H.ψ (R.map h ⊚ 𝟙 (R.obj c))           := (psi_target H _ _).symm
    _ = H.ψ (𝟙 (R.obj c') ⊚ R.map h)          := by rw [Category.comp_id, Category.id_comp]
    _ = H.ψ (𝟙 (R.obj c')) ⊚ L.map (R.map h)  := psi_source H _ _
-- #endregion

-- #region same-size
/-- Both hom-sets have two elements, and `ignore` is still not adjoint to itself. -/
theorem same_size_not_enough (H : HomAdjunction ignore ignore) : False := by
  have t : H.φ (d := .it) (c := .it) true = H.φ (d := .it) (c := .it) false :=
    (H.target (d := .it) (c := .it) (c' := .it) true false).trans (Bool.false_xor _)
  have e : true = false := (H.ψ_φ (d := .it) (c := .it) true).symm.trans
    ((congrArg (H.ψ (d := .it) (c := .it)) t).trans (H.ψ_φ (d := .it) (c := .it) false))
  cases e
-- #endregion

/-! ### Building and using adjunctions -/

-- #region compose
/-- `E → D → C` with the left adjoints, and back with the right ones in the other order. -/
def compose {L₁ : Functor E D} {R₁ : Functor D E} {L₂ : Functor D C} {R₂ : Functor C D}
    (H₁ : HomAdjunction L₁ R₁) (H₂ : HomAdjunction L₂ R₂) :
    HomAdjunction (L₂.comp L₁) (R₁.comp R₂) where
  φ f := H₁.φ (H₂.φ f)
  ψ g := H₂.ψ (H₁.ψ g)
  ψ_φ f := (congrArg H₂.ψ (H₁.ψ_φ (H₂.φ f))).trans (H₂.ψ_φ f)
  φ_ψ g := (congrArg H₁.φ (H₂.φ_ψ (H₁.ψ g))).trans (H₁.φ_ψ g)
  target h f := (congrArg H₁.φ (H₂.target h f)).trans (H₁.target (R₂.map h) (H₂.φ f))
  source f k := (congrArg H₁.φ (H₂.source f (L₁.map k))).trans (H₁.source (H₂.φ f) k)
-- #endregion

-- #region initial
theorem left_keeps_initial {L : Functor D C} {R : Functor C D} (H : HomAdjunction L R)
    {i : D} (hi : IsInitial i) : IsInitial (L.obj i) := by
  intro x
  obtain ⟨g, only⟩ := hi (R.obj x)
  refine ⟨H.ψ g, fun f => ?_⟩
  rw [← only (H.φ f), H.ψ_φ]
-- #endregion

end Cats.II.L5_2.Solutions
