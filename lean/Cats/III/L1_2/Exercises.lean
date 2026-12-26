/-
Lecture III 1.2: EXERCISES. Replace each `sorry` with a proof.

Open the `lean/` folder in an editor with Lean 4 support, or run `lake build` in it.
A finished exercise makes the "declaration uses `sorry`" warning disappear.

Useful:
  `α.naturality f`     for `f : A ⟶ B`:  G.map f ⊚ α.app A = α.app B ⊚ F.map f
  `congrFun h x`       from `h : p = q` get `p x = q x`
  `NatTrans.ext`       two natural transformations are equal if all components are
  `show …`             restate the goal in a form that is equal by unfolding definitions
  `omega`              proves statements about `+`, `-` and `≤` on numbers
-/
import Cats.III.L1_2.Defs
namespace Cats.III.L1_2.Exercises
open Cats Cats.I.L3_1 Cats.II.L3_1 Cats.III.L1_2

universe u₁ v₁ u₂ v₂

-- #region out_of_sum
theorem handlers_handle {J X : Type} {A : J → Type} (h : (j : J) → A j → X) :
    handlers (handle h) = h := by
  sorry

theorem handle_handlers {J X : Type} {A : J → Type} (g : (j : J) × A j → X) :
    handle (handlers g) = g := by
  sorry
-- #endregion

-- #region ran_order
theorem ran_order {I A C : Type} {leA : A → A → Prop} {leC : C → C → Prop}
    (hA : IsPreorder leA) (hC : IsPreorder leC) {K : I → A} {D : I → C} {R : A → C}
    (hR : IsRanOrder leA leC K D R) (G : A → C) (mono : ∀ a a', leA a a' → leC (G a) (G a')) :
    (∀ i, leC (G (K i)) (D i)) ↔ ∀ a, leC (G a) (R a) := by
  sorry
-- #endregion

-- #region limit_is_ran
theorem limit_is_ran {J : Type u₁} [Category.{u₁, v₁} J] {C : Type u₂} [Category.{u₂, v₂} C]
    {D : Functor J C} {l : C} (π : Cone D l) (h : IsLimit π) :
    IsRan (forget J) D (Functor.const Pt l) π := by
  sorry
-- #endregion

-- #region sum_by
theorem there_and_back {k d : Type} {G : Functor Type Type} (h : G.obj k → d) :
    specialise (generalise h) = h := by
  sorry

theorem back_and_there {k d : Type} {G : Functor Type Type} (α : NatTrans G (power k d)) :
    generalise (specialise α) = α := by
  sorry
-- #endregion

-- #region pullback_yes
theorem pullback_yes {A : Type} (χ : A → Bool) :
    IsPullback (Obj := Type) (P := { x // χ x = true }) χ yes Subtype.val (fun _ => ()) := by
  sorry
-- #endregion

-- #region hit_unique
theorem hit_unique {S A : Type} (m : S → A) (χ : A → Prop)
    (h : IsPullback (Obj := Type) χ holds m (fun _ => ())) : χ = hit m := by
  sorry
-- #endregion

-- #region stage_round
theorem part_ask {X : Stages} (S : Part X) : S.ask.part = S := by
  sorry

theorem ask_part {X : Stages} (χ : StageMap X Omega) : χ.part.ask = χ := by
  sorry
-- #endregion

-- #region enriched_reads
theorem enriched_yesNo {O : Type} (r : O → O → Bool) :
    (∃ E : Enriched yesNo O, E.hom = r) ↔ IsPreorder (fun a b => r a b = true) := by
  sorry

theorem enriched_minutes {O : Type} (E : Enriched minutes O) (a b c : O) :
    E.hom a a = 0 ∧ E.hom a c ≤ E.hom b c + E.hom a b := by
  sorry
-- #endregion

-- #region budget
theorem budget (z a b : Nat) : minutes.le (minutes.tensor z a) b ↔ minutes.le z (b - a) := by
  sorry

def selfEnriched : Enriched minutes Nat where
  hom a b := b - a
  id a := by sorry
  comp a b c := by sorry
-- #endregion

-- #region rel_adjoint
theorem total {A B : Type} {R : A → B → Prop} {S : B → A → Prop} (h : RelAdj R S) (a : A) :
    ∃ b, R a b := by
  sorry

theorem single_valued {A B : Type} {R : A → B → Prop} {S : B → A → Prop} (h : RelAdj R S)
    {a : A} {b b' : B} (r : R a b) (r' : R a b') : b = b' := by
  sorry

theorem graph_adjoint {A B : Type} (f : A → B) :
    RelAdj (fun a b => f a = b) (fun b a => f a = b) := by
  sorry
-- #endregion

end Cats.III.L1_2.Exercises
