/-
Lecture II 6.1: EXERCISES. Replace each `sorry` with a proof or a definition.

For `adj : Adjunction L R`, from `Defs.lean`:
  `toRight adj f`          the translation of `f : L.obj d ⟶ c`, an arrow `d ⟶ R.obj c`
  `toLeft adj g`           the translation of `g : d ⟶ R.obj c`, an arrow `L.obj d ⟶ c`
  `toLeft_toRight adj f`   `toLeft adj (toRight adj f) = f`, and `toRight_toLeft adj g` the other one
  `toRight_after adj f k`  `toRight adj (k ⊚ f) = R.map k ⊚ toRight adj f`
  `toRight_before adj f h` `toRight adj (f ⊚ L.map h) = toRight adj f ⊚ h`

Useful tactics: `rw [h]`, `rw [← h]`, `funext x`, `intro`, `constructor`, `obtain ⟨x, hx⟩ := h`,
`omega` (linear arithmetic on `Nat`), and `show t`, which restates the goal as `t` if both
compute to the same thing. If `rw` cannot see a pattern that is there, give it the arrows.
-/
import Cats.II.L6_1.Defs
namespace Cats.II.L6_1.Exercises
open Cats Cats.II.L6_1 Cats.I.L2_1

universe u v u₁ v₁ u₂ v₂

/-! ### The recipe -/

-- #region sum_adjunction
/-- `+ ⊣ Δ`. -/
def sumAdjunction : Adjunction sumFunctor (diag Type) := sorry
-- #endregion

-- #region pair_natural
/-- The naturality square for `Δ ⊣ ×`, in both directions at once. -/
theorem pair_natural {C : Type u} [Category.{u, v} C] [Products C] {c' c a b a' b' : C}
    (h : c' ⟶ c) (p : c ⟶ a) (q : c ⟶ b) (j : a ⟶ a') (k : b ⟶ b') :
    pair (j ⊚ (p ⊚ h)) (k ⊚ (q ⊚ h)) = pair (j ⊚ fst) (k ⊚ snd) ⊚ (pair p q ⊚ h) := sorry
-- #endregion

-- #region initial_adjunction
/-- If `i` is initial, then `pick i` is left adjoint to `bang`. -/
def initialAdjunction {C : Type u} [Category.{u, v} C] (i : C) (to : ∀ c, i ⟶ c)
    (only : ∀ {c} (f g : i ⟶ c), f = g) : Adjunction (pick i) (bang C) := sorry
-- #endregion

/-! ### Adjunctions in general -/

section
variable {C : Type u₁} [Category.{u₁, v₁} C] {D : Type u₂} [Category.{u₂, v₂} D]

-- #region limit_of_adjoint
/-- If `Δ` has a right adjoint, then the counit at `K` is a limit cone over `K`. -/
theorem limit_of_adjoint {J : Type u} [Category.{u, v} J] {R : Functor (Functor J C) C}
    (adj : Adjunction (delta J C) R) (K : Functor J C) :
    IsLimit (l := R.obj K) (adj.counit.app K) := sorry
-- #endregion

-- #region left_preserves_coproduct
/-- A left adjoint sends coproducts to coproducts. -/
theorem left_preserves_coproduct {L : Functor D C} {R : Functor C D} (adj : Adjunction L R)
    {a b s : D} {i : a ⟶ s} {j : b ⟶ s} (h : IsCoproduct i j) :
    IsCoproduct (L.map i) (L.map j) := sorry
-- #endregion
end

-- #region distributive
/-- The distributive law: `(A + B) × X`, with the injections "times X", is a coproduct. -/
theorem distributive (A B X : Type) :
    IsCoproduct (C := Type) (s := (A ⊕ B) × X)
      ((times X).map (A := A) (B := A ⊕ B) Sum.inl) ((times X).map (A := B) (B := A ⊕ B) Sum.inr) :=
  sorry
-- #endregion

-- #region option_no_adjoint
/-- `Option` is not a left adjoint... -/
theorem option_no_right (R : Functor Type Type) (adj : Adjunction optionFunctor R) : False := sorry

/-- ...and not a right adjoint. -/
theorem option_no_left (L : Functor Type Type) (adj : Adjunction L optionFunctor) : False := sorry
-- #endregion

/-! ### Orders -/

-- #region rounding
/-- Truncated subtraction is left adjoint to addition. -/
theorem sub_add (k : Nat) : Galois (fun n : Nat => n - k) (fun m => m + k) := sorry

/-- Whole division is right adjoint to multiplication, if we do not divide by zero. -/
theorem mul_div (k : Nat) (hk : 0 < k) : Galois (fun n : Nat => n * k) (fun m => m / k) := sorry

/-- Adding 1 has no right adjoint. -/
theorem no_right (g : Nat → Nat) : ¬ Galois (fun n : Nat => n + 1) g := sorry
-- #endregion

-- #region quantifiers
theorem some_ignore {X Y : Type} : Galois (someY (X := X) (Y := Y)) ignoreY := sorry

theorem ignore_every {X Y : Type} : Galois (ignoreY (X := X) (Y := Y)) everyY := sorry
-- #endregion

end Cats.II.L6_1.Exercises
