/-
Lecture 2.2: SOLUTIONS. Spoilers! Work in `Exercises.lean` first.
-/
import Cats.I.L2_2.Defs
namespace Cats.I.L2_2.Solutions
open Cats Cats.I.L2_2
open Cats.I.L2_1 (Injective Surjective IsIso Epi Mono)

universe u v
variable {Obj : Type u} [Category.{u, v} Obj]

-- #region inj_mono
theorem inj_mono {A B : Type} (f : A → B) (inj : Injective f) :
    Mono (Obj := Type) f := by
  intro C h₁ h₂ h                -- h : f ⊚ h₁ = f ⊚ h₂
  funext z                       -- to show h₁ = h₂, test them at an arbitrary z
  apply inj                      -- enough: f (h₁ z) = f (h₂ z)
  exact congrFun h z
-- #endregion

-- #region mono_inj
theorem mono_inj {A B : Type} (f : A → B)
    (mono : Mono (Obj := Type) f) : Injective f := by
  intro x₁ x₂ hx                 -- hx : f x₁ = f x₂
  have h : point x₁ = point x₂ := by
    apply mono Unit
    funext _
    exact hx
  exact congrFun h ()            -- equal arrows have equal values at ()
-- #endregion

-- #region id_mono
theorem id_mono (A : Obj) : Mono (𝟙 A) := by
  intro C h₁ h₂ h
  rw [Category.id_comp, Category.id_comp] at h
  exact h
-- #endregion

-- #region mono_comp
theorem mono_comp {A B C : Obj} (f : A ⟶ B) (g : B ⟶ C)
    (hf : Mono f) (hg : Mono g) : Mono (g ⊚ f) := by
  intro D k₁ k₂ h
  apply hf
  apply hg
  rw [← Category.assoc, ← Category.assoc]
  exact h
-- #endregion

-- #region mono_of_comp
theorem mono_of_comp {A B C : Obj} (f : A ⟶ B) (g : B ⟶ C)
    (h : Mono (g ⊚ f)) : Mono f := by
  intro D k₁ k₂ hk
  apply h
  rw [Category.assoc, Category.assoc, hk]
-- #endregion

-- #region split_mono
theorem split_mono {A B : Obj} (f : A ⟶ B) (r : B ⟶ A)
    (hr : r ⊚ f = 𝟙 A) : Mono f := by
  intro C h₁ h₂ h
  calc h₁ = (r ⊚ f) ⊚ h₁ := by rw [hr, Category.id_comp]
    _     = r ⊚ (f ⊚ h₁) := Category.assoc ..
    _     = r ⊚ (f ⊚ h₂) := by rw [h]
    _     = (r ⊚ f) ⊚ h₂ := (Category.assoc ..).symm
    _     = h₂           := by rw [hr, Category.id_comp]
-- #endregion

-- #region retraction
open Classical in
theorem retraction {A B : Type} (f : A → B) (inj : Injective f) (a₀ : A) :
    ∃ r : B → A, ∀ x, r (f x) = x := by
  -- on the image: go back. Everywhere else: a₀.
  refine ⟨fun y => if h : ∃ x, f x = y then choose h else a₀, ?_⟩
  intro x
  have hit : ∃ x', f x' = f x := ⟨x, rfl⟩
  simp only [dite_eq_left hit]        -- f x is in the image, so the first case applies
  exact inj _ _ (choose_spec hit)
-- #endregion

-- #region balanced
theorem epi_split_mono_iso {A B : Obj} (f : A ⟶ B) (r : B ⟶ A)
    (hr : r ⊚ f = 𝟙 A) (hf : Epi f) : IsIso f := by
  refine ⟨r, hr, ?_⟩
  apply hf                       -- enough: (f ⊚ r) ⊚ f = 𝟙 B ⊚ f
  rw [Category.assoc, hr, Category.comp_id, Category.id_comp]
-- #endregion

-- #region zero_one
theorem zero_one (m n : Nat) (h : 0 = 1) : m = n := by
  calc m = m * 1 := (Nat.mul_one m).symm
    _    = m * 0 := by rw [← h]
    _    = n * 0 := by rw [Nat.mul_zero, Nat.mul_zero]
    _    = n * 1 := by rw [← h]
    _    = n     := Nat.mul_one n
-- #endregion

-- #region empty_unique
theorem empty_unique {A : Type} (g h : Empty → A) : g = h := by
  funext v                       -- v : Empty, which cannot happen
  nomatch v
-- #endregion

-- #region to_empty_iso
theorem to_empty_iso {A : Type} (g : A → Empty) : IsIso (Obj := Type) g := by
  refine ⟨fromEmpty, ?_, ?_⟩
  · funext a                     -- an a : A would give g a : Empty
    exact nomatch g a
  · funext v
    nomatch v
-- #endregion

-- #region points_separate
theorem points_separate {A B : Type} (f g : A → B)
    (h : ∀ p : Unit → A, f ∘ p = g ∘ p) : f = g := by
  funext a
  exact congrFun (h (point a)) ()
-- #endregion

-- #region prop_lean
theorem imp_trans (P Q R : Prop) : (P → Q) → (Q → R) → (P → R) :=
  fun f g p => g (f p)

theorem and_left (P Q : Prop) : P ∧ Q → P :=
  fun h => h.1

theorem contrapositive (P Q : Prop) : (P → Q) → (¬ Q → ¬ P) :=
  fun f nq p => nq (f p)

theorem not_not_intro (P : Prop) : P → ¬ ¬ P :=
  fun p np => np p
-- #endregion

-- #region even_iff
theorem even_iff (n : Nat) : evenBool n = true ↔ EvenProp n := by
  constructor
  · intro h
    have h' : n % 2 = 0 := by simpa [evenBool] using h
    exact ⟨n / 2, by omega⟩
  · intro ⟨k, hk⟩
    have h' : n % 2 = 0 := by omega
    simp [evenBool, h']
-- #endregion

end Cats.I.L2_2.Solutions
