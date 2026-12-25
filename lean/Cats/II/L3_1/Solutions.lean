/-
Lecture 3.1: SOLUTIONS. Spoilers! Work in `Exercises.lean` first.
-/
import Cats.II.L3_1.Defs
namespace Cats.II.L3_1.Solutions
open Cats Cats.I.L2_1 Cats.II.L3_1

universe u v u₁ v₁

section
variable {Obj : Type u} [Category.{u, v} Obj]

-- #region equaliser_mono
/-- The homework from the lecture: an equaliser can be cancelled on the left. -/
theorem equaliser_mono {A B E : Obj} {f g : A ⟶ B} {e : E ⟶ A}
    (H : IsEqualiser f g e) : Mono e := by
  intro X m₁ m₂ h
  exact H.unique m₁ m₂ h
-- #endregion

-- #region epi_equaliser
/-- An equaliser that is also epi: the question was trivial, and the answer is an isomorphism. -/
theorem epi_equaliser {A B E : Obj} {f g : A ⟶ B} {e : E ⟶ A}
    (H : IsEqualiser f g e) (he : Epi e) : f = g ∧ IsIso e := by
  have fg : f = g := he _ f g H.agree
  -- Now `𝟙 A` is a cone, so it factors through `e`.
  obtain ⟨m, hm⟩ := H.factor (𝟙 A) (by rw [fg])
  refine ⟨fg, m, ?_, hm⟩
  -- `m ⊚ e` and `𝟙 E` agree after `e`.
  apply H.unique
  rw [← Category.assoc, hm, Category.id_comp, Category.comp_id]
-- #endregion

-- #region pullback_terminal
/-- Over a terminal object, a pullback is the same as a product. -/
theorem pullback_terminal {A B C P : Obj} (hC : IsTerminal C) (f : A ⟶ C) (g : B ⟶ C)
    (p : P ⟶ A) (q : P ⟶ B) : IsPullback f g p q ↔ IsProduct p q := by
  constructor
  · intro H
    exact ⟨fun p' q' => H.factor p' q' (hC.unique _ _), H.unique⟩
  · intro H
    exact ⟨hC.unique _ _, fun p' q' _ => H.factor p' q', H.unique⟩
-- #endregion

-- #region pullback_from_equaliser
/-- First all pairs, then keep those that agree. -/
theorem pullback_from_equaliser {A B C R E : Obj} {f : A ⟶ C} {g : B ⟶ C}
    {p : R ⟶ A} {q : R ⟶ B} {e : E ⟶ R}
    (hR : IsProduct p q) (hE : IsEqualiser (f ⊚ p) (g ⊚ q) e) :
    IsPullback f g (p ⊚ e) (q ⊚ e) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← Category.assoc, ← Category.assoc]
    exact hE.agree
  · intro X p' q' h
    obtain ⟨r, hp, hq⟩ := hR.factor p' q'          -- the pair ⟨p', q'⟩
    obtain ⟨m, hm⟩ := hE.factor r (by rw [Category.assoc, Category.assoc, hp, hq, h])
    exact ⟨m, by rw [Category.assoc, hm, hp], by rw [Category.assoc, hm, hq]⟩
  · intro X m n hp hq
    apply hE.unique
    apply hR.unique
    · rw [← Category.assoc, ← Category.assoc]; exact hp
    · rw [← Category.assoc, ← Category.assoc]; exact hq
-- #endregion

-- #region pullback_mono
/-- A pullback of a mono is a mono: joining with a unique key never duplicates a row. -/
theorem pullback_mono {A B C P : Obj} {f : A ⟶ C} {g : B ⟶ C} {p : P ⟶ A} {q : P ⟶ B}
    (H : IsPullback f g p q) (hg : Mono g) : Mono p := by
  intro X m₁ m₂ h
  refine H.unique m₁ m₂ h ?_
  apply hg
  -- g ⊚ q ⊚ m₁ = f ⊚ p ⊚ m₁ = f ⊚ p ⊚ m₂ = g ⊚ q ⊚ m₂
  rw [← Category.assoc, ← Category.assoc, ← H.square, Category.assoc, Category.assoc, h]
-- #endregion

-- #region mono_iff_pullback
/-- Mono is a statement about a limit. -/
theorem mono_iff_pullback {A B : Obj} (f : A ⟶ B) :
    Mono f ↔ IsPullback f f (𝟙 A) (𝟙 A) := by
  constructor
  · intro hf
    refine ⟨rfl, ?_, ?_⟩
    · intro X p' q' h
      exact ⟨p', Category.id_comp p', by rw [Category.id_comp]; exact hf _ p' q' h⟩
    · intro X m n h _
      rwa [Category.id_comp, Category.id_comp] at h
  · intro H X h₁ h₂ h
    obtain ⟨m, hm₁, hm₂⟩ := H.factor h₁ h₂ h
    rw [← hm₁, hm₂]
-- #endregion

-- #region coequaliser_epi
/-- The mirror image of the homework. Prove it directly, or read `equaliser_mono` in `Op Obj`. -/
theorem coequaliser_epi {A B Q : Obj} {f g : A ⟶ B} {q : B ⟶ Q}
    (H : IsCoequaliser f g q) : Epi q := by
  intro X m₁ m₂ h
  exact H.unique m₁ m₂ h
-- #endregion

-- #region coequaliser_hom
/-- Arrows out of a coequaliser are the arrows out of `B` that respect the gluing. -/
theorem coequaliser_hom {C : Type u} [Category.{u, 0} C] {A B Q : C} {f g : A ⟶ B} {q : B ⟶ Q}
    (H : IsCoequaliser f g q) (X : C) :
    IsEqualiser (Obj := Type) (A := B ⟶ X) (B := A ⟶ X) (E := Q ⟶ X)
      (fun h => h ⊚ f) (fun h => h ⊚ g) (fun m => m ⊚ q) := by
  refine ⟨?_, ?_, ?_⟩
  · funext m
    show (m ⊚ q) ⊚ f = (m ⊚ q) ⊚ g
    rw [Category.assoc, H.agree, Category.assoc]
  · intro S p hp
    -- For each `s` there is a factorisation. Choose one; it is the only one anyway.
    have ex : ∀ s, ∃ m : Q ⟶ X, m ⊚ q = p s := fun s => H.factor (p s) (congrFun hp s)
    exact ⟨fun s => Classical.choose (ex s), funext fun s => Classical.choose_spec (ex s)⟩
  · intro S m n h
    funext s
    exact H.unique (m s) (n s) (congrFun h s)
-- #endregion

-- #region coequaliser_epi_dual
/-- The same, without a new proof: use the theorem about equalisers in the opposite category. -/
theorem coequaliser_epi' {A B Q : Obj} {f g : A ⟶ B} {q : B ⟶ Q}
    (H : IsCoequaliser f g q) : Epi q :=
  fun X m₁ m₂ h => equaliser_mono ((coequaliser_iff_op f g q).mp H) (⟨X⟩ : Op Obj) m₁ m₂ h
-- #endregion

end

-- #region quot
/-- Lean's quotient is a coequaliser. -/
theorem coeq_isCoequaliser {A B : Type} (f g : A → B) :
    IsCoequaliser (Obj := Type) f g (Coeq.mk f g) := by
  refine ⟨?_, ?_, ?_⟩
  · funext a
    exact Quot.sound ⟨a, rfl, rfl⟩
  · intro X h hh
    refine ⟨Quot.lift h ?_, rfl⟩
    intro x y ⟨a, hx, hy⟩
    rw [← hx, ← hy]
    exact congrFun hh a
  · intro X m n h
    funext c
    obtain ⟨x, rfl⟩ := Quot.exists_rep c
    exact congrFun h x
-- #endregion

-- #region hom_preserves
/-- The functor `C(a, -)` preserves every limit. -/
theorem hom_preserves {J : Type u₁} [Category.{u₁, v₁} J] {C : Type u} [Category.{u, 0} C]
    (a : C) (K : Functor J C) : PreservesLimit (homFrom a) K := by
  intro l π hπ
  refine ⟨?_, ?_⟩
  · intro S μ
    -- Fixing `s` turns the cone of sets `μ` into a cone over `K` with apex `a`.
    let cone (s : S) : Cone K a :=
      { app := fun j => μ.app j s
        naturality := fun k =>
          (congrFun (μ.naturality k) s).trans (Category.comp_id (μ.app _ s)).symm }
    have ex : ∀ s, ∃ m : a ⟶ l, π.precomp m = cone s := fun s => hπ.factor (cone s)
    refine ⟨fun s => Classical.choose (ex s), NatTrans.ext fun j => funext fun s => ?_⟩
    exact congrArg (fun ν => NatTrans.app ν j) (Classical.choose_spec (ex s))
  · intro S m n h
    funext s
    apply hπ.unique
    exact NatTrans.ext fun j => congrFun (congrArg (fun ν => NatTrans.app ν j) h) s
-- #endregion

end Cats.II.L3_1.Solutions
