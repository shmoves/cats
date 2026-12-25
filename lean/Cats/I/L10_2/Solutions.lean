/-
Solutions for Lecture 10.2.
-/
import Cats.I.L10_2.Defs
namespace Cats.I.L10_2.Solutions
open Cats.I.L10_1 (MonadOn constF)

-- #region points
def toArrows {M : Type} (m : ElemMonoid M) : ArrowMonoid M where
  μ := m.μ
  η := m.η
  assoc := funext fun ((x, y), z) => m.assoc x y z
  left  := funext fun ((), x) => m.left x
  right := funext fun (x, ()) => m.right x

def toElements {M : Type} (m : ArrowMonoid M) : ElemMonoid M where
  μ := m.μ
  η := m.η
  assoc x y z := congrFun m.assoc ((x, y), z)
  left  x := congrFun m.left ((), x)
  right x := congrFun m.right (x, ())
-- #endregion

-- #region sums
def forced {X : Type} : X ⊕ X → X
  | .inl x => x
  | .inr x => x

def everyType (X : Type) : MonoidObj sums X where
  μ := forced
  η := fun e => e.elim
  assoc := by funext v; rcases v with (_ | _) | _ <;> rfl
  left  := by
    funext v
    cases v with
    | inl e => exact e.elim
    | inr x => rfl
  right := by
    funext v
    cases v with
    | inl x => rfl
    | inr e => exact e.elim

theorem no_other {X : Type} (m : MonoidObj sums X) : m.μ = forced := by
  funext v
  cases v with
  | inl x => exact congrFun m.right (.inl x)
  | inr x => exact congrFun m.left (.inr x)
-- #endregion

-- #region append
def appendMonoid : MonoidObj withPairs listF where
  μ := { app := fun A p => List.append (α := A) p.1 p.2, naturality := fun _ => funext fun _ => List.map_append }
  η := { app := fun _ _ => [], naturality := fun _ => rfl }
  assoc := NatTrans.ext fun _ => funext fun ((xs, ys), zs) => List.append_assoc xs ys zs
  left  := NatTrans.ext fun _ => funext fun ((), xs) => List.nil_append xs
  right := NatTrans.ext fun _ => funext fun (xs, ()) => List.append_nil xs
-- #endregion

-- #region id-const
theorem id_no_pairs (m : MonoidObj withPairs (Functor.id Type)) : False :=
  (m.η.app Empty ()).elim

def constAnd : MonoidObj withPairs (constF Bool) where
  μ := { app := fun _ (x, y) => x && y, naturality := fun _ => rfl }
  η := { app := fun _ _ => true, naturality := fun _ => rfl }
  assoc := NatTrans.ext fun _ => funext fun ((x, y), z) => Bool.and_assoc x y z
  left  := NatTrans.ext fun _ => funext fun ((), x) => Bool.true_and x
  right := NatTrans.ext fun _ => funext fun (x, ()) => Bool.and_true x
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
  assoc _ := funext fun (x, (y, (z, a))) => congrArg (·, a) (m.assoc x y z)
  left_unit  _ := funext fun (x, a) => congrArg (·, a) (m.left x)
  right_unit _ := funext fun (x, a) => congrArg (·, a) (m.right x)

/-- Naturality: `μ` and `η` never touch the value `a`, and the tag does not depend on it. -/
theorem mu_at {M A : Type} (t : MonadOn (tag M)) (x y : M) (a : A) :
    t.μ.app A (x, (y, a)) = ((t.μ.app Unit (x, (y, ()))).1, a) :=
  (congrFun (t.μ.naturality (A := Unit) (B := A) fun _ => a) (x, (y, ()))).symm

theorem eta_at {M A : Type} (t : MonadOn (tag M)) (a : A) :
    t.η.app A a = ((t.η.app Unit ()).1, a) :=
  (congrFun (t.η.naturality (A := Unit) (B := A) fun _ => a) ()).symm

def monoidOfMonad {M : Type} (t : MonadOn (tag M)) : ElemMonoid M where
  μ := fun (x, y) => (t.μ.app Unit (x, (y, ()))).1
  η := fun _ => (t.η.app Unit ()).1
  assoc x y z := by
    have h : t.μ.app Unit (t.μ.app (M × Unit) (x, (y, (z, ()))))
           = t.μ.app Unit (x, t.μ.app Unit (y, (z, ()))) :=
      congrFun (t.assoc Unit) (x, (y, (z, ())))
    rw [mu_at t x y (z, ()), mu_at t y z ()] at h
    exact congrArg Prod.fst h
  left x := by
    have h : t.μ.app Unit (t.η.app (M × Unit) (x, ())) = (x, ()) := congrFun (t.left_unit Unit) (x, ())
    rw [eta_at t (x, ())] at h
    exact congrArg Prod.fst h
  right x := by
    have h : t.μ.app Unit (x, t.η.app Unit ()) = (x, ()) := congrFun (t.right_unit Unit) (x, ())
    rw [eta_at t ()] at h
    exact congrArg Prod.fst h

theorem same_monoid {M : Type} (m : ElemMonoid M) : monoidOfMonad (monadOfMonoid m) = m := rfl
-- #endregion

end Cats.I.L10_2.Solutions
