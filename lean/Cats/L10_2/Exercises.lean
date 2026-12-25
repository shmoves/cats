/-
Exercises for Lecture 10.2. Replace each `sorry`. Solutions are in `Solutions.lean`.
-/
import Cats.L10_2.Defs
namespace Cats.L10_2.Exercises

-- #region points
def toArrows {M : Type} (m : ElemMonoid M) : ArrowMonoid M where
  mu  := m.mu
  eta := m.eta
  assoc := sorry
  left  := sorry
  right := sorry

def toElements {M : Type} (m : ArrowMonoid M) : ElemMonoid M where
  mu  := m.mu
  eta := m.eta
  assoc x y z := sorry
  left  x := sorry
  right x := sorry
-- #endregion

-- #region sums
def forced {X : Type} : X ⊕ X → X
  | .inl x => x
  | .inr x => x

def everyType (X : Type) : MonoidObj sums X where
  mu  := forced
  eta := fun e => e.elim
  assoc := sorry
  left  := sorry
  right := sorry

theorem no_other {X : Type} (m : MonoidObj sums X) : m.mu = forced := by
  sorry
-- #endregion

-- #region append
def appendMonoid : MonoidObj withPairs listF where
  mu  := { app := fun A p => List.append (α := A) p.1 p.2, naturality := sorry }
  eta := { app := fun _ _ => [], naturality := sorry }
  assoc := sorry
  left  := sorry
  right := sorry
-- #endregion

-- #region id-const
def constF (M : Type) : Functor Type Type where
  obj _ := M
  map _ := id
  map_id _ := rfl
  map_comp _ _ := rfl

theorem id_no_pairs (m : MonoidObj withPairs (Functor.id Type)) : False := by
  sorry

theorem const_no_monad {M : Type} (m : MonadOn (constF M)) (x y : M) : x = y := by
  sorry
-- #endregion

-- #region writer
/-- Pair with a fixed type `M`. -/
def tag (M : Type) : Functor Type Type where
  obj A := M × A
  map f := times id f
  map_id _ := rfl
  map_comp _ _ := rfl

def monadOfMonoid {M : Type} (m : ElemMonoid M) : MonadOn (tag M) where
  eta := { app := fun _ a => (m.eta (), a), naturality := fun _ => rfl }
  mu  := { app := fun _ (x, (y, a)) => (m.mu (x, y), a), naturality := fun _ => rfl }
  assoc _ := sorry
  left  _ := sorry
  right _ := sorry

def monoidOfMonad {M : Type} (t : MonadOn (tag M)) : ElemMonoid M where
  mu  := fun (x, y) => (t.mu.app Unit (x, (y, ()))).1
  eta := fun _ => (t.eta.app Unit ()).1
  assoc x y z := sorry
  left  x := sorry
  right x := sorry
-- #endregion

end Cats.L10_2.Exercises
