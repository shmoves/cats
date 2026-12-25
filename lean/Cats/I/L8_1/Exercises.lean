/-
Lecture 8.1: EXERCISES. Replace each `sorry` with a proof or a program.

New in this file:
  `A ⨯ B`            the chosen product of two objects (typed `\X`); `A × B` is Lean's type of pairs
  `pair f g`         the arrow into a product with components `f` and `g`
  `cross f g`        the arrow `f × g` between two products
  `eval`, `lam g`    evaluation, and the unique arrow that belongs to `g`
  `exp A B`          the function object, written `B^A` on paper
  `toOne A`          the only arrow from `A` to the terminal object `one`

The equations are named after what they say:
  `fst_pair f g`     : fst ⊚ pair f g = f            (and `snd_pair`)
  `cross_pair f g a b` : cross f g ⊚ pair a b = pair (f ⊚ a) (g ⊚ b)
  `cross_comp A h k` : cross h (𝟙 A) ⊚ cross k (𝟙 A) = cross (h ⊚ k) (𝟙 A)
  `eval_lam g`       : eval ⊚ cross (lam g) (𝟙 A) = g
-/
import Cats.I.L8_1.Defs
namespace Cats.I.L8_1.Exercises
open Cats Cats.I.L2_1 Cats.I.L8_1

universe u v

/-! ### Function objects -/

-- #region functions_isFunctionObject
theorem functions_isFunctionObject (A B : Type) : IsFunctionObject (functions A B) := by
  sorry
-- #endregion

-- #region tables_isFunctionObject
theorem tables_isFunctionObject (B : Type) : IsFunctionObject (tables B) := by
  sorry
-- #endregion

section
variable {Obj : Type u} [Category.{u, v} Obj] [HasProducts Obj]

-- #region self_factor
/-- Only the identity explains a function object by itself. -/
theorem self_factor {A B : Obj} {c : Candidate A B} (hc : IsFunctionObject c)
    (k : c.obj ⟶ c.obj) (hk : Factorises c c k) : k = 𝟙 c.obj := by
  sorry
-- #endregion

-- #region function_object_unique
theorem function_object_unique {A B : Obj} {c d : Candidate A B}
    (hc : IsFunctionObject c) (hd : IsFunctionObject d) :
    ∃ h : c.obj ⟶ d.obj, Factorises c d h ∧ IsIso h := by
  sorry
-- #endregion
end

/-! ### Currying -/

-- #region round_trips
theorem uncurry_curry {A B C : Type} (f : A × B → C) : uncurry (curry f) = f := by
  sorry

theorem curry_uncurry {A B C : Type} (f : A → (B → C)) : curry (uncurry f) = f := by
  sorry
-- #endregion

-- #region flip
/-- The same function, waiting for its arguments in the other order. -/
def flip {A B C : Type} (f : A → (B → C)) : B → (A → C) :=
  sorry
-- #endregion

section
variable {Obj : Type u} [Category.{u, v} Obj] [CartesianClosed Obj]

-- #region lam_fusion
theorem lam_fusion {Z Y A B : Obj} (g : Z ⨯ A ⟶ B) (k : Y ⟶ Z) :
    lam g ⊚ k = lam (g ⊚ cross k (𝟙 A)) := by
  sorry
-- #endregion

-- #region post
/-- "Compose with `g` afterwards", as an arrow between function objects. -/
def post (A : Obj) {B C : Obj} (g : B ⟶ C) : exp A B ⟶ exp A C :=
  sorry
-- #endregion

/-! ### Names -/

-- #region names
/-- The arrow `A ⟶ B` that a global element `n` of the function object stands for. -/
def unname {A B : Obj} (n : one ⟶ exp A B) : A ⟶ B :=
  eval ⊚ pair (n ⊚ toOne A) (𝟙 A)

/-- The global element that stands for the arrow `f`. -/
def name {A B : Obj} (f : A ⟶ B) : one ⟶ exp A B :=
  lam (f ⊚ snd)

theorem unname_name {A B : Obj} (f : A ⟶ B) : unname (name f) = f := by
  sorry
-- #endregion

-- #region zero_object
/-- If there is at most one arrow out of `one`, then no two arrows can be told apart. -/
theorem zero_object (init : ∀ {X : Obj} (f g : (one : Obj) ⟶ X), f = g)
    {A B : Obj} (f g : A ⟶ B) : f = g := by
  sorry
-- #endregion
end

/-! ### Powers -/

-- #region powers
/-- `A^0` has exactly one element. -/
theorem power_zero (A : Type) : ∃ f : Empty → A, ∀ g : Empty → A, g = f := by
  sorry

/-- `1^A` has exactly one element. -/
theorem one_power (A : Type) : ∃ f : A → Unit, ∀ g : A → Unit, g = f := by
  sorry

/-- `A^1` is isomorphic to `A`. -/
theorem power_one (A : Type) :
    IsIso (Obj := Type) (A := Unit → A) (B := A) (fun f => f ()) := by
  sorry
-- #endregion

end Cats.I.L8_1.Exercises
