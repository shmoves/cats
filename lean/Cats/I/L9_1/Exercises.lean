/-
Lecture 9.1: EXERCISES. Replace each `sorry` with a proof or a definition.

Open the `lean/` folder in VS Code (with the Lean 4 extension), or run `lake build` in it.
A finished exercise makes the "declaration uses `sorry`" warning disappear.

From `Cats/NatTrans.lean`, for `α : NatTrans F G`:
  `α.app A : F.obj A ⟶ G.obj A`                              the component at `A`
  `α.naturality f : G.map f ⊚ α.app A = α.app B ⊚ F.map f`   the square of `f : A ⟶ B`

Tactics that are enough for this file:
  `rw [h]`, `rw [← h]`   rewrite with an equation, left to right or right to left
  `funext x`             to show that two functions are equal, show it at an arbitrary x
  `congrFun h x`         from `h : p = q` get `p x = q x`
  `cases m with`         one goal per constructor (`cases m <;> rfl` if all are `rfl`)
  `induction xs with`    the same, plus an induction hypothesis
  `obtain ⟨a, b⟩ := h`   take apart an "and" or an "exists"
  `show t`               restate the goal as `t`, if both compute to the same thing
-/
import Cats.I.L9_1.Defs
namespace Cats.I.L9_1.Exercises
open Cats Cats.I.L9_1 Cats.I.L2_1

universe u₁ v₁ u₂ v₂
variable {C : Type u₁} [Category.{u₁, v₁} C] {D : Type u₂} [Category.{u₂, v₂} D]

/-! ### Squares -/

-- #region squares
/-- Any family makes the squares of identities commute. -/
theorem square_id (F G : Functor C D) (app : (A : C) → (F.obj A ⟶ G.obj A)) (A : C) :
    G.map (𝟙 A) ⊚ app A = app A ⊚ F.map (𝟙 A) := by
  sorry

/-- If the squares of `f` and `g` commute, so does the square of `g ⊚ f`. -/
theorem square_comp (F G : Functor C D) (app : (A : C) → (F.obj A ⟶ G.obj A))
    {A B X : C} (g : B ⟶ X) (f : A ⟶ B)
    (sf : G.map f ⊚ app A = app B ⊚ F.map f)
    (sg : G.map g ⊚ app B = app X ⊚ F.map g) :
    G.map (g ⊚ f) ⊚ app A = app X ⊚ F.map (g ⊚ f) := by
  sorry
-- #endregion

-- #region epi_determines
theorem epi_determines {F G : Functor C D} (α β : NatTrans F G) {A B : C} (f : A ⟶ B)
    (epi : Epi (F.map f)) (h : α.app A = β.app A) : α.app B = β.app B := by
  sorry
-- #endregion

/-! ### Natural isomorphisms -/

-- #region inverse_natural
/-- If every component has an inverse, the inverses are natural too. -/
def inverseNat {F G : Functor C D} (α : NatTrans F G)
    (inv : (A : C) → (G.obj A ⟶ F.obj A))
    (left : ∀ A, inv A ⊚ α.app A = 𝟙 (F.obj A))
    (right : ∀ A, α.app A ⊚ inv A = 𝟙 (G.obj A)) : NatTrans G F where
  app := inv
  naturality {A B} f := by
    sorry
-- #endregion

-- #region switch_no_iso
theorem switch_no_iso (α : NatTrans swapF stillF) : ¬ IsNatIso α := by
  sorry
-- #endregion

/-! ### Polymorphic functions -/

-- #region safeTail
/-- Fill in the function first. Then `naturality` has to be about `Option` after `List`. -/
def safeTail {A : Type} : List A → Option (List A) :=
  sorry

def safeTailNat : NatTrans listF (optionF.comp listF) where
  app _ := safeTail
  naturality f := by
    sorry
-- #endregion

-- #region reverse_natural
/-- Useful: `List.map_cons`, `List.reverse_cons`, `List.map_append`. -/
theorem reverse_natural {A B : Type} (f : A → B) (xs : List A) :
    List.map f xs.reverse = (List.map f xs).reverse := by
  sorry
-- #endregion

-- #region sort_not_natural
theorem sort_not_natural :
    ¬ ∃ α : NatTrans listF listF, α.app Nat = sortNat := by
  sorry
-- #endregion

-- #region flatten
/-- Two layers of `Option` become one. -/
def flattenNat : NatTrans (optionF.comp optionF) optionF where
  app _ := fun
    | some m => m
    | none   => none
  naturality f := by
    sorry
-- #endregion

-- #region reverseIf_natural
/-- Useful: `unfold reverseIf`, `List.length_map`, `split`, `List.map_reverse`. -/
theorem reverseIf_natural (p : Nat → Bool) {A B : Type} (f : A → B) (xs : List A) :
    List.map f (reverseIf p xs) = reverseIf p (List.map f xs) := by
  sorry
-- #endregion

-- #region filter_free
/-- Not a naturality square, but still a theorem for free. Proof by induction. -/
theorem filter_free {A B : Type} (f : A → B) (p : B → Bool) (xs : List A) :
    List.filter p (List.map f xs) = List.map f (List.filter (fun a => p (f a)) xs) := by
  sorry
-- #endregion

/-! ### Two arguments, and one value -/

-- #region fst_natural
/-- Two functors from pairs of types to types: "take both" and "take the first". -/
def bothF : Bifunctor Type Type Type where
  obj P := P.1 × P.2
  map h := fun x => (h.1 x.1, h.2 x.2)
  map_id _ := rfl
  map_comp _ _ := rfl

def firstF : Bifunctor Type Type Type where
  obj P := P.1
  map h := h.1
  map_id _ := rfl
  map_comp _ _ := rfl

def fstNat : NatTrans bothF firstF where
  app _ := fun x => x.1
  naturality h := by
    sorry
-- #endregion

-- #region reader_determined
/-- The component at `R`, used on the identity, decides everything. -/
theorem reader_determined {R : Type} {G : Functor Type Type} (α : NatTrans (readerF R) G)
    (A : Type) (g : R → A) : α.app A g = G.map g (α.app R (fun r => r)) := by
  sorry
-- #endregion

end Cats.I.L9_1.Exercises
