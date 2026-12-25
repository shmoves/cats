/-
Lecture 2.1: SOLUTIONS. Spoilers! Work in `Exercises.lean` first.
-/
import Cats.I.L2_1.Defs
namespace Cats.I.L2_1.Solutions
open Cats Cats.I.L2_1

universe u v
variable {Obj : Type u} [Category.{u, v} Obj]

-- #region inverse_unique
theorem inverse_unique {A B : Obj} (f : A ⟶ B) (g h : B ⟶ A)
    (hg : g ⊚ f = 𝟙 A) (hh : f ⊚ h = 𝟙 B) : g = h := by
  calc g = g ⊚ 𝟙 B     := (Category.comp_id g).symm
    _    = g ⊚ (f ⊚ h) := by rw [hh]
    _    = (g ⊚ f) ⊚ h := (Category.assoc g f h).symm
    _    = 𝟙 A ⊚ h     := by rw [hg]
    _    = h           := Category.id_comp h
-- #endregion

-- #region iso_comp
theorem iso_comp {A B C : Obj} (f : A ⟶ B) (g : B ⟶ C)
    (hf : IsIso f) (hg : IsIso g) : IsIso (g ⊚ f) := by
  obtain ⟨f', f'f, ff'⟩ := hf
  obtain ⟨g', g'g, gg'⟩ := hg
  refine ⟨f' ⊚ g', ?_, ?_⟩
  · -- (f' ∘ g') ∘ (g ∘ f) = 𝟙 A
    rw [Category.assoc, ← Category.assoc g' g f, g'g, Category.id_comp, f'f]
  · -- (g ∘ f) ∘ (f' ∘ g') = 𝟙 C
    rw [Category.assoc, ← Category.assoc f f' g', ff', Category.id_comp, gg']
-- #endregion

-- #region bijective_iso
/-- Injective + surjective gives a two-sided inverse. The inverse needs `Classical.choose`:
surjectivity promises that a preimage exists, but does not hand us one. -/
theorem bijective_iso {A B : Type} (f : A → B)
    (inj : Injective f) (surj : Surjective f) : IsIso (Obj := Type) f := by
  let g : B → A := fun y => Classical.choose (surj y)
  have fg : ∀ y, f (g y) = y := fun y => Classical.choose_spec (surj y)
  refine ⟨g, ?_, ?_⟩
  · funext x                     -- g ∘ f = id, tested at x
    exact inj _ _ (fg (f x))
  · funext y                     -- f ∘ g = id, tested at y
    exact fg y
-- #endregion

-- #region image_factor
/-- The image of `f`: elements of `B` bundled with a proof that something hits them. -/
def Image {A B : Type} (f : A → B) : Type := { y : B // ∃ x, f x = y }

def abstraction {A B : Type} (f : A → B) : A → Image f := fun x => ⟨f x, x, rfl⟩
def modelling   {A B : Type} (f : A → B) : Image f → B := fun y => y.val

theorem image_factor {A B : Type} (f : A → B) :
    Surjective (abstraction f) ∧ Injective (modelling f)
      ∧ modelling f ∘ abstraction f = f := by
  refine ⟨?_, ?_, rfl⟩
  · intro ⟨y, x, hx⟩
    exact ⟨x, Subtype.ext hx⟩
  · intro y₁ y₂ h
    exact Subtype.ext h
-- #endregion

-- #region cantor
theorem cantor (e : Nat → (Nat → Bool)) : ¬ Surjective e := by
  intro surj
  -- the diagonal, flipped
  obtain ⟨n, hn⟩ := surj (fun k => !(e k k))
  -- evaluate both sides at n itself
  have h : e n n = !(e n n) := congrFun hn n
  cases hb : e n n <;> simp [hb] at h
-- #endregion

-- #region surj_epi
theorem surj_epi {A B : Type} (f : A → B) (surj : Surjective f) :
    Epi (Obj := Type) f := by
  intro C g₁ g₂ h                -- h : g₁ ⊚ f = g₂ ⊚ f
  funext y                       -- to show g₁ = g₂, test them at an arbitrary y
  obtain ⟨x, hx⟩ := surj y       -- y is hit by some x
  rw [← hx]
  exact congrFun h x             -- and the composites agree at x
-- #endregion

-- #region epi_surj
theorem epi_surj {A B : Type} (f : A → B)
    (epi : Epi (Obj := Type) f) : Surjective f := by
  intro y
  -- g₁ asks "is this point hit by f?"; g₂ always answers "yes"
  have h : (fun b => ∃ x, f x = b) = (fun _ => True) := by
    apply epi Prop
    funext x
    exact propext ⟨fun _ => trivial, fun _ => ⟨x, rfl⟩⟩
  -- cancelling f: the answer is "yes" everywhere, in particular at y
  exact cast (congrFun h y).symm trivial
-- #endregion

-- #region epi_comp
theorem epi_comp {A B C : Obj} (f : A ⟶ B) (g : B ⟶ C)
    (hf : Epi f) (hg : Epi g) : Epi (g ⊚ f) := by
  intro D k₁ k₂ h
  apply hg
  apply hf
  rw [Category.assoc, Category.assoc]
  exact h
-- #endregion

-- #region epi_of_comp
theorem epi_of_comp {A B C : Obj} (f : A ⟶ B) (g : B ⟶ C)
    (h : Epi (g ⊚ f)) : Epi g := by
  intro D k₁ k₂ hk
  apply h
  rw [← Category.assoc, ← Category.assoc, hk]
-- #endregion

-- #region split_epi
theorem split_epi {A B : Obj} (f : A ⟶ B) (s : B ⟶ A)
    (hs : f ⊚ s = 𝟙 B) : Epi f := by
  intro C g₁ g₂ h
  calc g₁ = g₁ ⊚ (f ⊚ s) := by rw [hs, Category.comp_id]
    _     = (g₁ ⊚ f) ⊚ s := (Category.assoc ..).symm
    _     = (g₂ ⊚ f) ⊚ s := by rw [h]
    _     = g₂ ⊚ (f ⊚ s) := Category.assoc ..
    _     = g₂           := by rw [hs, Category.comp_id]

theorem iso_epi {A B : Obj} (f : A ⟶ B) (hf : IsIso f) : Epi f := by
  obtain ⟨g, _, fg⟩ := hf
  exact split_epi f g fg
-- #endregion

-- #region up_epi
theorem up_epi : Epi up := by
  intro C g₁ g₂ _
  -- unwrap both arrows: each is just a proof of the same fact, so they are equal
  obtain ⟨p₁⟩ := g₁
  obtain ⟨p₂⟩ := g₂
  rfl

theorem up_not_iso : ¬ IsIso up := by
  intro ⟨g, _⟩
  -- g : hi ⟶ lo would be a proof of False
  exact g.down
-- #endregion

end Cats.I.L2_1.Solutions
