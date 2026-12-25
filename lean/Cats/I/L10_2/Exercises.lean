/-
Exercises for Lecture 10.2. Replace each `sorry`. Solutions are in `Solutions.lean`.
-/
import Cats.I.L10_2.Defs
namespace Cats.I.L10_2.Exercises
open Cats.I.L10_1 (MonadOn constF)

-- #region points
def toArrows {M : Type} (m : ElemMonoid M) : ArrowMonoid M where
  μ := m.μ
  η := m.η
  assoc := sorry
  left  := sorry
  right := sorry

def toElements {M : Type} (m : ArrowMonoid M) : ElemMonoid M where
  μ := m.μ
  η := m.η
  assoc x y z := sorry
  left  x := sorry
  right x := sorry
-- #endregion

-- #region sums
def forced {X : Type} : X ⊕ X → X
  | .inl x => x
  | .inr x => x

def everyType (X : Type) : MonoidObj sums X where
  μ := forced
  η := fun e => e.elim
  assoc := sorry
  left  := sorry
  right := sorry

theorem no_other {X : Type} (m : MonoidObj sums X) : m.μ = forced := by
  sorry
-- #endregion

-- #region append
def appendMonoid : MonoidObj withPairs listF where
  μ := { app := fun A p => List.append (α := A) p.1 p.2, naturality := sorry }
  η := { app := fun _ _ => [], naturality := sorry }
  assoc := sorry
  left  := sorry
  right := sorry
-- #endregion

-- #region id-const
theorem id_no_pairs (m : MonoidObj withPairs (Functor.id Type)) : False := by
  sorry

def constAnd : MonoidObj withPairs (constF Bool) where
  μ := { app := fun _ (x, y) => x && y, naturality := sorry }
  η := { app := fun _ _ => true, naturality := sorry }
  assoc := sorry
  left  := sorry
  right := sorry
-- #endregion

-- #region writer
/-- Pair with a fixed type `M`. -/
def tag (M : Type) : Functor Type Type where
  obj A := M × A
  map f := cross id f
  map_id _ := rfl
  map_comp _ _ := rfl

def monadOfMonoid {M : Type} (m : ElemMonoid M) : MonadOn (tag M) where
  η := { app := fun _ a => (m.η (), a), naturality := fun _ => rfl }
  μ := { app := fun _ (x, (y, a)) => (m.μ (x, y), a), naturality := fun _ => rfl }
  assoc _ := sorry
  left_unit  _ := sorry
  right_unit _ := sorry

def monoidOfMonad {M : Type} (t : MonadOn (tag M)) : ElemMonoid M where
  μ := fun (x, y) => (t.μ.app Unit (x, (y, ()))).1
  η := fun _ => (t.η.app Unit ()).1
  assoc x y z := sorry
  left  x := sorry
  right x := sorry
-- #endregion

end Cats.I.L10_2.Exercises
