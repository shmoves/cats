/-
Lecture II 5.2: EXERCISES. Replace each `sorry` with a proof or a definition.

Open the `lean/` folder in VS Code (with the Lean 4 extension), or run `lake build` in it.
A finished exercise makes the "declaration uses `sorry`" warning disappear.

For `H : HomAdjunction L R`:
  `H.φ f : d ⟶ R.obj c`     translate `f : L.obj d ⟶ c` to the right
  `H.ψ g : L.obj d ⟶ c`     translate `g : d ⟶ R.obj c` to the left
  `H.ψ_φ f`, `H.φ_ψ g`      there and back is the identity
  `H.target h f`            `φ (h ⊚ f) = R.map h ⊚ φ f`
  `H.source f k`            `φ (f ⊚ L.map k) = φ f ⊚ k`
For `A : Adjunction L R`:
  `eta A d`, `eps A c`      the components of unit and counit
  `toRight A f`, `toLeft A g`   the translations `φ f` and `ψ g`
  `triangle_L A d`, `triangle_R A c`, `toLeft_toRight A f`

Tactics that are enough for this file:
  `rw [h]`, `rw [← h]`      rewrite with an equation, left to right or right to left
  `calc`                    a chain of equations
  `cases b`                 one goal per constructor
  `obtain ⟨g, only⟩ := h`   take apart an "exists"
-/
import Cats.II.L5_2.Defs
namespace Cats.II.L5_2.Exercises
open Cats Cats.II.L5_2

universe u₁ v₁ u₂ v₂ u₃ v₃

variable {C : Type u₁} [Category.{u₁, v₁} C] {D : Type u₂} [Category.{u₂, v₂} D]
  {E : Type u₃} [Category.{u₃, v₃} E]

/-! ### Orders -/

-- #region galois
theorem ask_more (l r : Nat → Nat) (h : Galois l r) (d : Nat) : d ≤ r (l d) := by
  sorry

theorem spend_less (l r : Nat → Nat) (h : Galois l r) (c : Nat) : l (r c) ≤ c := by
  sorry

theorem l_monotone (l r : Nat → Nat) (h : Galois l r) {d d' : Nat} (k : d ≤ d') : l d ≤ l d' := by
  sorry

theorem l_r_l (l r : Nat → Nat) (h : Galois l r) (d : Nat) : l (r (l d)) = l d := by
  sorry
-- #endregion

-- #region order-unique
theorem order_unique (l r r' : Nat → Nat) (h : Galois l r) (h' : Galois l r') (c : Nat) :
    r c = r' c := by
  sorry
-- #endregion

/-! ### Unit and counit -/

-- #region truth-adjunction
def truthAdj : Adjunction inhabited asType where
  unit := {
    app := fun A => sorry        -- a function `A → asType.obj (inhabited.obj A)`
    naturality := fun _ => sorry }
  counit := {
    app := fun p => sorry        -- a proof that `inhabited.obj (asType.obj p)` implies `p`
    naturality := fun _ => sorry }
  triangle_left _ := sorry
  triangle_right _ := sorry
-- #endregion

-- #region no-way-back
/-- There is no family of functions back, natural or not. -/
theorem no_way_back (f : (A : Type) → Option A → A) : False := by
  sorry

/-- On the other side there is a natural family back. It forgets everything. -/
def allNone : NatTrans (Functor.id Pointed) (addDefault.comp dropDefault) where
  app X := ⟨fun _ => none, sorry⟩
  naturality _ := sorry

theorem allNone_loses :
    ∃ (X : Pointed) (x : X.carrier), (optionAdj.counit.app X).fn ((allNone.app X).fn x) ≠ x := by
  sorry
-- #endregion

-- #region button
/-- Pressing in both places works as well as pressing in none. -/
def pressed : Adjunction (Functor.id Button) (Functor.id Button) where
  unit   := { app := fun _ => true, naturality := sorry }
  counit := { app := fun _ => true, naturality := sorry }
  triangle_left _ := sorry
  triangle_right _ := sorry

/-- Pressing in exactly one place never works. -/
theorem matched (A : Adjunction (Functor.id Button) (Functor.id Button)) :
    A.counit.app .it = A.unit.app .it := by
  sorry
-- #endregion

-- #region counit-determined
/-- Two adjunctions between the same functors with equal units have equal counits. -/
theorem counit_determined {L : Functor D C} {R : Functor C D} (A B : Adjunction L R)
    (h : ∀ d, eta A d = eta B d) (c : C) : eps A c = eps B c := by
  sorry
-- #endregion

/-! ### Hom-sets -/

-- #region psi-natural
theorem psi_target {L : Functor D C} {R : Functor C D} (H : HomAdjunction L R)
    {d : D} {c c' : C} (h : c ⟶ c') (g : d ⟶ R.obj c) : H.ψ (R.map h ⊚ g) = h ⊚ H.ψ g := by
  sorry

theorem psi_source {L : Functor D C} {R : Functor C D} (H : HomAdjunction L R)
    {d d' : D} {c : C} (g : d ⟶ R.obj c) (k : d' ⟶ d) : H.ψ (g ⊚ k) = H.ψ g ⊚ L.map k := by
  sorry

/-- The square of the counit `ψ (𝟙 (R c))`. -/
theorem counit_square {L : Functor D C} {R : Functor C D} (H : HomAdjunction L R)
    {c c' : C} (h : c ⟶ c') :
    h ⊚ H.ψ (𝟙 (R.obj c)) = H.ψ (𝟙 (R.obj c')) ⊚ L.map (R.map h) := by
  sorry
-- #endregion

-- #region same-size
/-- Both hom-sets have two elements, and `ignore` is still not adjoint to itself. -/
theorem same_size_not_enough (H : HomAdjunction ignore ignore) : False := by
  sorry
-- #endregion

/-! ### Building and using adjunctions -/

-- #region compose
/-- `E → D → C` with the left adjoints, and back with the right ones in the other order. -/
def compose {L₁ : Functor E D} {R₁ : Functor D E} {L₂ : Functor D C} {R₂ : Functor C D}
    (H₁ : HomAdjunction L₁ R₁) (H₂ : HomAdjunction L₂ R₂) :
    HomAdjunction (L₂.comp L₁) (R₁.comp R₂) where
  φ f := sorry
  ψ g := sorry
  ψ_φ f := sorry
  φ_ψ g := sorry
  target h f := sorry
  source f k := sorry
-- #endregion

-- #region initial
theorem left_keeps_initial {L : Functor D C} {R : Functor C D} (H : HomAdjunction L R)
    {i : D} (hi : IsInitial i) : IsInitial (L.obj i) := by
  sorry
-- #endregion

end Cats.II.L5_2.Exercises
