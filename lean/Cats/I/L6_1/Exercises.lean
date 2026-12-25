/-
Lecture 6.1: EXERCISES. Replace each `sorry` with a proof or a definition.

A functor `F` has four fields:
  `F.obj A`        the object that A goes to
  `F.map f`        the arrow that f goes to
  `F.map_id A`     proves  F.map (𝟙 A) = 𝟙 (F.obj A)
  `F.map_comp g f` proves  F.map (g ⊚ f) = F.map g ⊚ F.map f

Here `Functor` is the one from `Cats/Functor.lean`, not the class built into Lean.
-/
import Cats.I.L6_1.Defs
namespace Cats.I.L6_1.Exercises
open Cats Cats.I.L2_1 Cats.I.L6_1

universe u₁ v₁ u₂ v₂
variable {C : Type u₁} [Category.{u₁, v₁} C] {D : Type u₂} [Category.{u₂, v₂} D]

/-! ### What functors preserve and reflect -/

-- #region map_iso
theorem map_iso (F : Functor C D) {A B : C} (f : A ⟶ B)
    (h : IsIso f) : IsIso (F.map f) := by
  sorry
-- #endregion

-- #region map_split_epi
theorem map_split_epi (F : Functor C D) {A B : C} (f : A ⟶ B) (s : B ⟶ A)
    (h : f ⊚ s = 𝟙 B) : F.map f ⊚ F.map s = 𝟙 (F.obj B) := by
  sorry
-- #endregion

-- #region reflects_iso
/-- Useful: `full B A k` gives an arrow of `C` that `F` sends to `k`.
`apply faithful` turns the goal `p = q` into `F.map p = F.map q`. -/
theorem reflects_iso (F : Functor C D) (faithful : Faithful F) (full : Full F)
    {A B : C} (f : A ⟶ B) (h : IsIso (F.map f)) : IsIso f := by
  sorry
-- #endregion

/-! ### Orders, monoids and sets as categories -/

-- #region monotone
def ofMonotone {P Q : Type} [Preorder P] [Preorder Q] (m : P → Q)
    (mono : ∀ a b, Preorder.le a b → Preorder.le (m a) (m b)) :
    Functor (OrderCat P) (OrderCat Q) where
  obj a := ⟨m a.pt⟩
  map f := sorry
  map_id := sorry
  map_comp := sorry

theorem toMonotone {P Q : Type} [Preorder P] [Preorder Q]
    (F : Functor (OrderCat P) (OrderCat Q)) (a b : P) (h : Preorder.le a b) :
    Preorder.le (F.obj ⟨a⟩).pt (F.obj ⟨b⟩).pt :=
  sorry
-- #endregion

-- #region length
instance : Monoid Nat where
  one := 0
  mul a b := a + b
  one_mul := Nat.zero_add
  mul_one := Nat.add_zero
  mul_assoc := Nat.add_assoc

instance {A : Type} : Monoid (List A) where
  one := []
  mul xs ys := xs ++ ys
  one_mul _ := rfl
  mul_one := List.append_nil
  mul_assoc := List.append_assoc

/-- Useful: `List.length_append : (xs ++ ys).length = xs.length + ys.length`. -/
def lengthFunctor (A : Type) : Functor (MonoidCat (List A)) (MonoidCat Nat) where
  obj _ := .star
  map xs := List.length xs
  map_id := sorry
  map_comp := sorry
-- #endregion

-- #region from_discrete
def fromDiscrete {A : Type} (p : A → D) : Functor (Discrete A) D where
  obj a := p a.pt
  map {a b} e := sorry
  map_id := sorry
  map_comp := sorry
-- #endregion

/-! ### Type constructors -/

-- #region erase
theorem erase_comp {A B X : Type} (g : B → X) (f : A → B) :
    eraseMap (g ∘ f) = eraseMap g ∘ eraseMap f := by
  sorry

theorem erase_not_id : eraseMap (fun n : Nat => n) ≠ (fun v => v) := by
  sorry
-- #endregion

-- #region no_functor
theorem no_functor : ¬ ∃ F : Functor Type Type, ∀ A, F.obj A = (A → Empty) := by
  intro ⟨F, h⟩
  let k : Empty → Unit := fun _ => ()
  -- F.map k, read as a function between the types we are told about
  have k' : (Empty → Empty) → (Unit → Empty) :=
    cast (by rw [← h Empty, ← h Unit]; rfl) (F.map (A := Empty) (B := Unit) k)
  sorry
-- #endregion

-- #region twist
/-- `s A` rearranges the values of `Option A`, and doing it twice changes nothing.
Useful: `optionFunctor.map_id` and `optionFunctor.map_comp`. -/
def twist (s : (A : Type) → Option A → Option A)
    (ss : ∀ (A : Type) (v : Option A), s A (s A v) = v) : Functor Type Type where
  obj := Option
  map {A B} f := fun v => s B (optionMap f (s A v))
  map_id := sorry
  map_comp := sorry
-- #endregion

end Cats.I.L6_1.Exercises
