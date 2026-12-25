/-
Lecture II 6.1: SOLUTIONS.
-/
import Cats.II.L6_1.Defs
namespace Cats.II.L6_1.Solutions
open Cats Cats.II.L6_1 Cats.I.L2_1

universe u v u₁ v₁ u₂ v₂

/-! ### The recipe -/

-- #region sum_adjunction
/-- `+ ⊣ Δ`. -/
def sumAdjunction : Adjunction sumFunctor (diag Type) where
  unit   := { app := fun _ => (Sum.inl, Sum.inr), naturality := fun _ => rfl }
  counit :=
    { app := fun _ => fun | .inl c => c | .inr c => c
      naturality := fun _ => by funext s; cases s <;> rfl }
  triangle_left _ := by funext s; cases s <;> rfl
  triangle_right _ := rfl
-- #endregion

-- #region pair_natural
/-- The naturality square for `Δ ⊣ ×`, in both directions at once. -/
theorem pair_natural {C : Type u} [Category.{u, v} C] [Products C] {c' c a b a' b' : C}
    (h : c' ⟶ c) (p : c ⟶ a) (q : c ⟶ b) (j : a ⟶ a') (k : b ⟶ b') :
    pair (j ⊚ (p ⊚ h)) (k ⊚ (q ⊚ h)) = pair (j ⊚ fst) (k ⊚ snd) ⊚ (pair p q ⊚ h) := by
  rw [pair_before p q h, pair_pair]
-- #endregion

-- #region initial_adjunction
/-- If `i` is initial, then `pick i` is left adjoint to `bang`. -/
def initialAdjunction {C : Type u} [Category.{u, v} C] (i : C) (to : ∀ c, i ⟶ c)
    (only : ∀ {c} (f g : i ⟶ c), f = g) : Adjunction (pick i) (bang C) where
  unit   := { app := fun _ => (), naturality := fun _ => rfl }
  counit := { app := fun c => to c, naturality := fun _ => only _ _ }
  triangle_left _ := only _ _
  triangle_right _ := rfl
-- #endregion

/-! ### Adjunctions in general -/

section
variable {C : Type u₁} [Category.{u₁, v₁} C] {D : Type u₂} [Category.{u₂, v₂} D]

-- #region limit_of_adjoint
/-- If `Δ` has a right adjoint, then the counit at `K` is a limit cone over `K`. -/
theorem limit_of_adjoint {J : Type u} [Category.{u, v} J] {R : Functor (Functor J C) C}
    (adj : Adjunction (delta J C) R) (K : Functor J C) :
    IsLimit (l := R.obj K) (adj.counit.app K) where
  factor {c} μ := ⟨toRight adj (d := c) (c := K) μ, toLeft_toRight adj (d := c) (c := K) μ⟩
  unique {c} f g h := by
    rw [← toRight_toLeft adj (c := K) f, ← toRight_toLeft adj (c := K) g]
    exact congrArg (toRight adj (d := c) (c := K)) h
-- #endregion

-- #region left_preserves_coproduct
/-- A left adjoint sends coproducts to coproducts. -/
theorem left_preserves_coproduct {L : Functor D C} {R : Functor C D} (adj : Adjunction L R)
    {a b s : D} {i : a ⟶ s} {j : b ⟶ s} (h : IsCoproduct i j) :
    IsCoproduct (L.map i) (L.map j) where
  factor p q := by
    obtain ⟨m, hi, hj⟩ := h.factor (toRight adj p) (toRight adj q)
    refine ⟨toLeft adj m, ?_, ?_⟩
    · rw [← toLeft_toRight adj (toLeft adj m ⊚ L.map i), toRight_before, toRight_toLeft, hi,
        toLeft_toRight]
    · rw [← toLeft_toRight adj (toLeft adj m ⊚ L.map j), toRight_before, toRight_toLeft, hj,
        toLeft_toRight]
  unique m n hi hj := by
    rw [← toLeft_toRight adj m, ← toLeft_toRight adj n]
    congr 1
    apply h.unique
    · rw [← toRight_before, ← toRight_before, hi]
    · rw [← toRight_before, ← toRight_before, hj]
-- #endregion
end

-- #region distributive
/-- The distributive law: `(A + B) × X`, with the injections "times X", is a coproduct. -/
theorem distributive (A B X : Type) :
    IsCoproduct (C := Type) (s := (A ⊕ B) × X)
      ((times X).map (A := A) (B := A ⊕ B) Sum.inl) ((times X).map (A := B) (B := A ⊕ B) Sum.inr) :=
  left_preserves_coproduct (curryAdjunction X) (sum_isCoproduct A B)
-- #endregion

-- #region option_no_adjoint
/-- `Option` is not a left adjoint... -/
theorem option_no_right (R : Functor Type Type) (adj : Adjunction optionFunctor R) : False := by
  -- two different functions out of `Option Empty`
  let f (b : Bool) : Option Empty → Bool := fun _ => b
  -- but only one out of `Empty`
  have same : toRight adj (d := Empty) (c := Bool) (f true)
      = toRight adj (d := Empty) (c := Bool) (f false) := funext fun e => e.elim
  have : f true = f false := by
    rw [← toLeft_toRight adj (d := Empty) (c := Bool) (f true), same]
    exact toLeft_toRight adj (d := Empty) (c := Bool) (f false)
  exact Bool.noConfusion (congrFun this none)

/-- ...and not a right adjoint. -/
theorem option_no_left (L : Functor Type Type) (adj : Adjunction L optionFunctor) : False := by
  -- two different functions `Unit → Option Unit`, but only one function `L Unit → Unit`
  let g (o : Option Unit) : Unit → Option Unit := fun _ => o
  have same : toLeft adj (d := Unit) (c := Unit) (g none)
      = toLeft adj (d := Unit) (c := Unit) (g (some ())) := rfl
  have : g none = g (some ()) := by
    rw [← toRight_toLeft adj (d := Unit) (c := Unit) (g none), same]
    exact toRight_toLeft adj (d := Unit) (c := Unit) (g (some ()))
  have at_unit : (none : Option Unit) = some () := congrFun this ()
  cases at_unit
-- #endregion

/-! ### Orders -/

-- #region rounding
/-- Truncated subtraction is left adjoint to addition. -/
theorem sub_add (k : Nat) : Galois (fun n : Nat => n - k) (fun m => m + k) := by
  intro n m
  show n - k ≤ m ↔ n ≤ m + k
  omega

/-- Whole division is right adjoint to multiplication, if we do not divide by zero. -/
theorem mul_div (k : Nat) (hk : 0 < k) : Galois (fun n : Nat => n * k) (fun m => m / k) := by
  intro n m
  exact (Nat.le_div_iff_mul_le hk).symm

/-- Adding 1 has no right adjoint. -/
theorem no_right (g : Nat → Nat) : ¬ Galois (fun n : Nat => n + 1) g := by
  intro h
  -- `0 ≤ g 0` is true, and `0 + 1 ≤ 0` is not
  exact Nat.not_succ_le_zero 0 ((h 0 0).mpr (Nat.zero_le (g 0)))
-- #endregion

-- #region quantifiers
theorem some_ignore {X Y : Type} : Galois (someY (X := X) (Y := Y)) ignoreY := by
  intro S T
  constructor
  · intro h (x, y) hs
    exact h x ⟨y, hs⟩
  · intro h x ⟨y, hs⟩
    exact h (x, y) hs

theorem ignore_every {X Y : Type} : Galois (ignoreY (X := X) (Y := Y)) everyY := by
  intro T S
  constructor
  · intro h x ht y
    exact h (x, y) ht
  · intro h (x, y) ht
    exact h x ht y
-- #endregion

end Cats.II.L6_1.Solutions
