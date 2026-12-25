/-
Lecture 5.1: SOLUTIONS. Spoilers! Work in `Exercises.lean` first.
-/
import Cats.I.L5_1.Defs
namespace Cats.I.L5_1.Solutions
open Cats Cats.I.L2_1 Cats.I.L5_1

universe u v
variable {Obj : Type u} [Category.{u, v} Obj]

-- #region sum_isCoproduct
theorem sum_isCoproduct (A B : Type) :
    IsCoproduct (Obj := Type) (C := A ⊕ B) Sum.inl Sum.inr where
  exists_med C' i' j' := ⟨copair i' j', rfl, rfl⟩
  unique C' m₁ m₂ hi hj := by
    funext s                       -- test m₁ and m₂ at an arbitrary s : A ⊕ B
    cases s with
    | inl a => exact congrFun hi a
    | inr b => exact congrFun hj b
-- #endregion

-- #region merged_fails
theorem merged_fails :
    ¬ IsCoproduct (Obj := Type) (C := Bool) (fun b : Bool => b) (fun b : Bool => b) := by
  intro h
  -- the challenger: Bool ⊕ Bool, where the two copies are kept apart
  obtain ⟨m, hl, hr⟩ := h.exists_med (Bool ⊕ Bool) Sum.inl Sum.inr
  have l : m true = Sum.inl true := congrFun hl true
  have r : m true = Sum.inr true := congrFun hr true
  rw [l] at r
  cases r                          -- inl and inr never give equal values
-- #endregion

-- #region coproduct_unique
theorem coproduct_unique {A B C D : Obj} {i : A ⟶ C} {j : B ⟶ C} {k : A ⟶ D} {l : B ⟶ D}
    (hC : IsCoproduct i j) (hD : IsCoproduct k l) :
    ∃ u : C ⟶ D, IsIso u ∧ u ⊚ i = k ∧ u ⊚ j = l := by
  obtain ⟨u, ui, uj⟩ := hC.exists_med D k l
  obtain ⟨w, wk, wl⟩ := hD.exists_med C i j
  refine ⟨u, ⟨w, ?_, ?_⟩, ui, uj⟩
  · apply hC.unique
    · rw [Category.assoc, ui, wk, Category.id_comp]
    · rw [Category.assoc, uj, wl, Category.id_comp]
  · apply hD.unique
    · rw [Category.assoc, wk, ui, Category.id_comp]
    · rw [Category.assoc, wl, uj, Category.id_comp]
-- #endregion

-- #region fusion
theorem fusion {A B C D E : Obj} {i : A ⟶ C} {j : B ⟶ C} (hC : IsCoproduct i j)
    (f : A ⟶ D) (g : B ⟶ D) (h : D ⟶ E) (m : C ⟶ D) (n : C ⟶ E)
    (mi : m ⊚ i = f) (mj : m ⊚ j = g)              -- m is [f, g]
    (ni : n ⊚ i = h ⊚ f) (nj : n ⊚ j = h ⊚ g) :    -- n is [h ∘ f, h ∘ g]
    h ⊚ m = n := by
  apply hC.unique
  · rw [Category.assoc, mi, ni]
  · rw [Category.assoc, mj, nj]
-- #endregion

-- #region injection_mono
theorem injection_mono {A B C : Obj} {i : A ⟶ C} {j : B ⟶ C}
    (hC : IsCoproduct i j) (t : B ⟶ A) : Mono i := by
  obtain ⟨r, ri, _⟩ := hC.exists_med A (𝟙 A) t     -- r is [id, t], so r ∘ i = id
  intro X g₁ g₂ h
  calc g₁ = (r ⊚ i) ⊚ g₁ := by rw [ri, Category.id_comp]
    _     = r ⊚ (i ⊚ g₁) := Category.assoc ..
    _     = r ⊚ (i ⊚ g₂) := by rw [h]
    _     = (r ⊚ i) ⊚ g₂ := (Category.assoc ..).symm
    _     = g₂           := by rw [ri, Category.id_comp]
-- #endregion

-- #region union_isCoproduct
theorem union_isCoproduct {X : Type} (S T : Subset X) :
    IsCoproduct (inUnionLeft S T) (inUnionRight S T) where
  exists_med C' i' j' :=
    ⟨⟨fun x h => h.elim (i'.down x) (j'.down x)⟩, rfl, rfl⟩
  unique C' m₁ m₂ _ _ := by
    obtain ⟨p₁⟩ := m₁               -- unwrap: each arrow is a proof of the same fact,
    obtain ⟨p₂⟩ := m₂
    rfl                            -- and two proofs of the same fact are equal
-- #endregion

-- #region flatten_loses
theorem flatten_loses {A : Type} :
    ¬ ∃ g : Option A → Option (Option A), ∀ s, g (flatten s) = s := by
  intro ⟨g, hg⟩
  have h₁ : g none = none      := hg none
  have h₂ : g none = some none := hg (some none)
  rw [h₁] at h₂
  cases h₂                         -- none and some none are different values
-- #endregion

-- #region tagged_iso
def toTagged {A B : Type} : A ⊕ B → Tagged A B
  | .inl a => ⟨false, a⟩
  | .inr b => ⟨true, b⟩

def fromTagged {A B : Type} : Tagged A B → A ⊕ B
  | ⟨false, a⟩ => .inl a
  | ⟨true, b⟩  => .inr b

theorem tagged_iso (A B : Type) : IsIso (Obj := Type) (toTagged (A := A) (B := B)) := by
  refine ⟨fromTagged, ?_, ?_⟩
  · funext s
    cases s <;> rfl
  · funext ⟨t, x⟩
    cases t <;> rfl
-- #endregion

end Cats.I.L5_1.Solutions
