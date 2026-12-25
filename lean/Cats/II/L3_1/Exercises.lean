/-
Lecture 3.1: EXERCISES. Replace each `sorry` with a proof.

Open the `lean/` folder in VS Code (with the Lean 4 extension), or run `lake build` in it.
A finished exercise makes the "declaration uses `sorry`" warning disappear.

The structures in `Defs.lean` have named parts. From `H : IsEqualiser f g e` you get
  `H.agree : f ⊚ e = g ⊚ e`                 it is a cone
  `H.factor p h : ∃ m, e ⊚ m = p`           from `h : f ⊚ p = g ⊚ p`
  `H.unique m n h : m = n`                  from `h : e ⊚ m = e ⊚ n`
`IsPullback` has `square` instead of `agree`. To build one: `refine ⟨?_, ?_, ?_⟩`.

Tactics that are enough for this file:
  `intro x`, `exact h`, `apply h`   as always
  `obtain ⟨m, hm⟩ := h`             take apart an "exists" or an "and"
  `rw [h]`, `rw [← h]`              rewrite with an equation
  `rw [Category.assoc]`             change `(h ⊚ g) ⊚ f` into `h ⊚ (g ⊚ f)`; with `←`, back
  `funext x`, `congrFun h x`        between an equation of functions and one of values
-/
import Cats.II.L3_1.Defs
namespace Cats.II.L3_1.Exercises
open Cats Cats.I.L2_1 Cats.II.L3_1

universe u v u₁ v₁

section
variable {Obj : Type u} [Category.{u, v} Obj]

-- #region equaliser_mono
/-- The homework from the lecture: an equaliser can be cancelled on the left. -/
theorem equaliser_mono {A B E : Obj} {f g : A ⟶ B} {e : E ⟶ A}
    (H : IsEqualiser f g e) : Mono e := by
  sorry
-- #endregion

-- #region epi_equaliser
/-- An equaliser that is also epi: the question was trivial, and the answer is an isomorphism. -/
theorem epi_equaliser {A B E : Obj} {f g : A ⟶ B} {e : E ⟶ A}
    (H : IsEqualiser f g e) (he : Epi e) : f = g ∧ IsIso e := by
  sorry
-- #endregion

-- #region pullback_terminal
/-- Over a terminal object, a pullback is the same as a product. -/
theorem pullback_terminal {A B C P : Obj} (hC : IsTerminal C) (f : A ⟶ C) (g : B ⟶ C)
    (p : P ⟶ A) (q : P ⟶ B) : IsPullback f g p q ↔ IsProduct p q := by
  sorry
-- #endregion

-- #region pullback_from_equaliser
/-- First all pairs, then keep those that agree. -/
theorem pullback_from_equaliser {A B C R E : Obj} {f : A ⟶ C} {g : B ⟶ C}
    {p : R ⟶ A} {q : R ⟶ B} {e : E ⟶ R}
    (hR : IsProduct p q) (hE : IsEqualiser (f ⊚ p) (g ⊚ q) e) :
    IsPullback f g (p ⊚ e) (q ⊚ e) := by
  sorry
-- #endregion

-- #region pullback_mono
/-- A pullback of a mono is a mono: joining with a unique key never duplicates a row. -/
theorem pullback_mono {A B C P : Obj} {f : A ⟶ C} {g : B ⟶ C} {p : P ⟶ A} {q : P ⟶ B}
    (H : IsPullback f g p q) (hg : Mono g) : Mono p := by
  sorry
-- #endregion

-- #region mono_iff_pullback
/-- Mono is a statement about a limit. -/
theorem mono_iff_pullback {A B : Obj} (f : A ⟶ B) :
    Mono f ↔ IsPullback f f (𝟙 A) (𝟙 A) := by
  sorry
-- #endregion

-- #region coequaliser_epi
/-- The mirror image of the homework. Prove it directly, or read `equaliser_mono` in `Op Obj`. -/
theorem coequaliser_epi {A B Q : Obj} {f g : A ⟶ B} {q : B ⟶ Q}
    (H : IsCoequaliser f g q) : Epi q := by
  sorry
-- #endregion

-- #region coequaliser_hom
/-- Arrows out of a coequaliser are the arrows out of `B` that respect the gluing. -/
theorem coequaliser_hom {C : Type u} [Category.{u, 0} C] {A B Q : C} {f g : A ⟶ B} {q : B ⟶ Q}
    (H : IsCoequaliser f g q) (X : C) :
    IsEqualiser (Obj := Type) (A := B ⟶ X) (B := A ⟶ X) (E := Q ⟶ X)
      (fun h => h ⊚ f) (fun h => h ⊚ g) (fun m => m ⊚ q) := by
  sorry
-- #endregion

end

-- #region quot
/-- Lean's quotient is a coequaliser. -/
theorem coeq_isCoequaliser {A B : Type} (f g : A → B) :
    IsCoequaliser (Obj := Type) f g (Coeq.mk f g) := by
  sorry
-- #endregion

-- #region hom_preserves
/-- The functor `C(a, -)` preserves every limit. -/
theorem hom_preserves {J : Type u₁} [Category.{u₁, v₁} J] {C : Type u} [Category.{u, 0} C]
    (a : C) (K : Functor J C) : PreservesLimit (homFrom a) K := by
  sorry
-- #endregion

end Cats.II.L3_1.Exercises
