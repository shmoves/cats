/-
Solutions for Lecture 10.2.
-/
import Cats.L10_2.Defs
namespace Cats.L10_2.Solutions

-- #region points
def toArrows {M : Type} (m : ElemMonoid M) : ArrowMonoid M where
  mu  := m.mu
  eta := m.eta
  assoc := funext fun ((x, y), z) => m.assoc x y z
  left  := funext fun ((), x) => m.left x
  right := funext fun (x, ()) => m.right x

def toElements {M : Type} (m : ArrowMonoid M) : ElemMonoid M where
  mu  := m.mu
  eta := m.eta
  assoc x y z := congrFun m.assoc ((x, y), z)
  left  x := congrFun m.left ((), x)
  right x := congrFun m.right (x, ())
-- #endregion

-- #region sums
def forced {X : Type} : X ⊕ X → X
  | .inl x => x
  | .inr x => x

def everyType (X : Type) : MonoidObj sums X where
  mu  := forced
  eta := fun e => e.elim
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

theorem no_other {X : Type} (m : MonoidObj sums X) : m.mu = forced := by
  funext v
  cases v with
  | inl x => exact congrFun m.right (.inl x)
  | inr x => exact congrFun m.left (.inr x)
-- #endregion

-- #region append
def appendMonoid : MonoidObj withPairs listF where
  mu  := { app := fun A p => List.append (α := A) p.1 p.2, naturality := fun _ => funext fun _ => List.map_append }
  eta := { app := fun _ _ => [], naturality := fun _ => rfl }
  assoc := NatTrans.ext fun _ => funext fun ((xs, ys), zs) => List.append_assoc xs ys zs
  left  := NatTrans.ext fun _ => funext fun ((), xs) => List.nil_append xs
  right := NatTrans.ext fun _ => funext fun (xs, ()) => List.append_nil xs
-- #endregion

-- #region id-const
def constF (M : Type) : Functor Type Type where
  obj _ := M
  map _ := id
  map_id _ := rfl
  map_comp _ _ := rfl

theorem id_no_pairs (m : MonoidObj withPairs (Functor.id Type)) : False :=
  (m.eta.app Empty ()).elim

theorem const_no_monad {M : Type} (m : MonadOn (constF M)) (x y : M) : x = y := by
  -- naturality of η: its value at any `x` is its value at the only point of `Unit`
  have same : ∀ x : M, m.eta.app M x = m.eta.app Unit () := fun x =>
    congrFun (m.eta.naturality (A := Unit) (B := M) fun _ => x) () |>.symm
  -- the unit law `μ ∘ η = id`, at `x` and at `y`
  have hx : m.mu.app Unit (m.eta.app M x) = x := congrFun (m.left Unit) x
  have hy : m.mu.app Unit (m.eta.app M y) = y := congrFun (m.left Unit) y
  rw [← hx, ← hy, same x, same y]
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
  assoc _ := funext fun (x, (y, (z, a))) => congrArg (·, a) (m.assoc x y z)
  left  _ := funext fun (x, a) => congrArg (·, a) (m.left x)
  right _ := funext fun (x, a) => congrArg (·, a) (m.right x)

/-- Naturality: `μ` and `η` never touch the value `a`, and the tag does not depend on it. -/
theorem mu_at {M A : Type} (t : MonadOn (tag M)) (x y : M) (a : A) :
    t.mu.app A (x, (y, a)) = ((t.mu.app Unit (x, (y, ()))).1, a) :=
  (congrFun (t.mu.naturality (A := Unit) (B := A) fun _ => a) (x, (y, ()))).symm

theorem eta_at {M A : Type} (t : MonadOn (tag M)) (a : A) :
    t.eta.app A a = ((t.eta.app Unit ()).1, a) :=
  (congrFun (t.eta.naturality (A := Unit) (B := A) fun _ => a) ()).symm

def monoidOfMonad {M : Type} (t : MonadOn (tag M)) : ElemMonoid M where
  mu  := fun (x, y) => (t.mu.app Unit (x, (y, ()))).1
  eta := fun _ => (t.eta.app Unit ()).1
  assoc x y z := by
    have h : t.mu.app Unit (t.mu.app (M × Unit) (x, (y, (z, ()))))
           = t.mu.app Unit (x, t.mu.app Unit (y, (z, ()))) :=
      congrFun (t.assoc Unit) (x, (y, (z, ())))
    rw [mu_at t x y (z, ()), mu_at t y z ()] at h
    exact congrArg Prod.fst h
  left x := by
    have h : t.mu.app Unit (t.eta.app (M × Unit) (x, ())) = (x, ()) := congrFun (t.left Unit) (x, ())
    rw [eta_at t (x, ())] at h
    exact congrArg Prod.fst h
  right x := by
    have h : t.mu.app Unit (x, t.eta.app Unit ()) = (x, ()) := congrFun (t.right Unit) (x, ())
    rw [eta_at t ()] at h
    exact congrArg Prod.fst h

theorem same_monoid {M : Type} (m : ElemMonoid M) : monoidOfMonad (monadOfMonoid m) = m := rfl
-- #endregion

end Cats.L10_2.Solutions
