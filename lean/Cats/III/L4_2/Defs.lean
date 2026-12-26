/-
Lecture III 4.2: Monad algebras, part 3. Definitions used by the chapter and the exercises.
`EM m` and its category are in `Cats/MonadAlgebra.lean`, `IsAlgebra` and `listM` are from II 9.2,
monoids and `fold` are from II 3.2, the monads themselves are from I 10.1.
-/
import Cats.MonadAlgebra
import Cats.Adjunction
import Cats.II.L3_2.Defs
namespace Cats.III.L4_2
open Cats
open Cats.I.L10_1 (MonadOn BindMonad listJoin)
open Cats.II.L3_2 (Mon MonHom fold fold_append lists natAdd)
open Cats.II.L9_2 (IsAlgebra listM)

universe u v

/-! ## From an algebra of the list monad to a monoid -/

section
variable {M : Type} {σ : List M → M}

-- #region two-laws
/-- The two laws of an algebra of the list monad, on elements. -/
theorem wrap (h : IsAlgebra listM ⟨M, σ⟩) (x : M) : σ [x] = x := congrFun h.unit x

theorem flatten (h : IsAlgebra listM ⟨M, σ⟩) (xss : List (List M)) :
    σ (listJoin xss) = σ (xss.map σ) := congrFun h.mult xss
-- #endregion

-- #region left-unit
/-- `e · x = x`, from the nested list `[[], [x]]`. -/
theorem unit_mul (h : IsAlgebra listM ⟨M, σ⟩) (x : M) : σ [σ [], x] = x :=
  calc σ [σ [], x]
    _ = σ [σ [], σ [x]]        := by rw [wrap h x]            -- first law, backwards
    _ = σ (listJoin [[], [x]]) := (flatten h [[], [x]]).symm  -- second law, backwards
    _ = σ [x]                  := rfl                         -- [] ++ [x] is [x]
    _ = x                      := wrap h x                    -- first law
-- #endregion

theorem mul_unit (h : IsAlgebra listM ⟨M, σ⟩) (x : M) : σ [x, σ []] = x :=
  calc σ [x, σ []]
    _ = σ [σ [x], σ []]        := by rw [wrap h x]
    _ = σ (listJoin [[x], []]) := (flatten h [[x], []]).symm
    _ = σ [x]                  := rfl
    _ = x                      := wrap h x

-- #region assoc
/-- `(x · y) · z = x · (y · z)`, from `[[x, y], [z]]` and `[[x], [y, z]]`. -/
theorem mul_assoc (h : IsAlgebra listM ⟨M, σ⟩) (x y z : M) : σ [σ [x, y], z] = σ [x, σ [y, z]] :=
  calc σ [σ [x, y], z]
    _ = σ [σ [x, y], σ [z]]        := by rw [wrap h z]
    _ = σ (listJoin [[x, y], [z]]) := (flatten h [[x, y], [z]]).symm
    _ = σ [x, y, z]                := rfl      -- here both cuttings meet
    _ = σ (listJoin [[x], [y, z]]) := rfl
    _ = σ [σ [x], σ [y, z]]        := flatten h [[x], [y, z]]
    _ = σ [x, σ [y, z]]            := by rw [wrap h x]
-- #endregion

-- #region split-first
/-- Cut a list after its first entry. This is why the values on longer lists are not free. -/
theorem split_first (h : IsAlgebra listM ⟨M, σ⟩) (x : M) (xs : List M) :
    σ (x :: xs) = σ [x, σ xs] :=
  calc σ (x :: xs)
    _ = σ (listJoin [[x], xs]) := by show _ = σ (x :: (xs ++ [])); rw [List.append_nil]
    _ = σ [σ [x], σ xs]        := flatten h [[x], xs]
    _ = σ [x, σ xs]            := by rw [wrap h x]
-- #endregion
end

/-! ## From a monoid to an algebra -/

-- #region mult-out
/-- Multiply the entries of a list out in the monoid `N`. -/
abbrev multOut (N : Mon) : List N.Carrier → N.Carrier := fold N (fun x => x)

/-- Flatten first, or multiply out the inner lists first: the same. -/
theorem multOut_join (N : Mon) (xss : List (List N.Carrier)) :
    multOut N (listJoin xss) = multOut N (xss.map (multOut N)) := by
  induction xss with
  | nil => rfl                                          -- no lists at all: the unit on both sides
  | cons xs xss ih =>
    calc multOut N (xs ++ listJoin xss)
      _ = N.mul (multOut N xs) (multOut N (listJoin xss)) := fold_append N _ xs _
      _ = N.mul (multOut N xs) (multOut N (xss.map (multOut N))) := by rw [ih]

theorem multOut_fits (N : Mon) : IsAlgebra listM ⟨N.Carrier, multOut N⟩ where
  unit := funext N.mul_one                              -- the product of [x] is x · e
  mult := funext (multOut_join N)
-- #endregion

/-! ## The two functors between monoids and list algebras -/

-- #region algebra-to-monoid
/-- An algebra of the list monad becomes a monoid, and an arrow of algebras a homomorphism. -/
def toMon : Functor (EM listM) Mon where
  obj a :=
    { Carrier := a.alg.carrier
      one := a.alg.act ([] : List a.alg.carrier)
      mul := fun x y => a.alg.act ([x, y] : List a.alg.carrier)
      one_mul := unit_mul a.laws
      mul_one := mul_unit a.laws
      mul_assoc := mul_assoc a.laws }
  map f :=
    { toFun := f.arrow
      map_one := congrFun f.comm []                     -- the square of `f` at the empty list
      map_mul := fun x y => congrFun f.comm [x, y] }    -- the square of `f` at a list of two
  map_id _ := rfl
  map_comp _ _ := rfl
-- #endregion

-- #region hom-square
/-- A homomorphism respects the product of any number of entries, not only of two. -/
theorem hom_multOut {M N : Mon} (h : M ⟶ N) (xs : List M.Carrier) :
    h.toFun (multOut M xs) = multOut N (xs.map h.toFun) := by
  induction xs with
  | nil => exact h.map_one
  | cons x xs ih =>
    calc h.toFun (M.mul x (multOut M xs))
      _ = N.mul (h.toFun x) (h.toFun (multOut M xs)) := h.map_mul _ _
      _ = N.mul (h.toFun x) (multOut N (xs.map h.toFun)) := by rw [ih]
-- #endregion

-- #region monoid-to-algebra
def toAlg : Functor Mon (EM listM) where
  obj N := ⟨⟨N.Carrier, multOut N⟩, multOut_fits N⟩
  map h := ⟨h.toFun, funext (hom_multOut h)⟩
  map_id _ := rfl
  map_comp _ _ := rfl
-- #endregion

theorem Mon.ext {M : Type} {m m' : M → M → M} {e e' : M} {a b c a' b' c'}
    (hm : m = m') (he : e = e') : (⟨M, m, e, a, b, c⟩ : Mon) = ⟨M, m', e', a', b', c'⟩ := by
  cases hm; cases he; rfl

-- #region round-trips
/-- Monoid, algebra, monoid: the same monoid, because `x · (y · e) = x · y`. -/
theorem toMon_toAlg (N : Mon) : toMon.obj (toAlg.obj N) = N :=
  Mon.ext (funext fun x => funext fun y => congrArg (N.mul x) (N.mul_one y)) rfl

/-- Algebra, monoid, algebra: multiplying out with the new product gives back the old `σ`. -/
theorem multOut_toMon (a : EM listM) (xs : List a.alg.carrier) :
    multOut (toMon.obj a) xs = a.alg.act xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    calc a.alg.act ([x, multOut (toMon.obj a) xs] : List a.alg.carrier)
      _ = a.alg.act ([x, a.alg.act xs] : List a.alg.carrier) := by rw [ih]
      _ = a.alg.act (x :: xs) := (split_first a.laws x xs).symm

theorem toAlg_toMon (a : EM listM) : toAlg.obj (toMon.obj a) = a := by
  obtain ⟨⟨M, σ⟩, laws⟩ := a
  have same : multOut (toMon.obj ⟨⟨M, σ⟩, laws⟩) = σ := funext (multOut_toMon ⟨⟨M, σ⟩, laws⟩)
  have alg : (toAlg.obj (toMon.obj ⟨⟨M, σ⟩, laws⟩)).alg = ⟨M, σ⟩ := congrArg (Algebra.mk M) same
  exact EM.ext alg
where
  EM.ext {a b : EM listM} (h : a.alg = b.alg) : a = b := by cases a; cases b; cases h; rfl

/-- On arrows there is nothing to do: neither functor changes the function. -/
example {a b : EM listM} (f : a ⟶ b) : (toMon.map f).toFun = f.arrow := rfl
example {M N : Mon} (h : M ⟶ N) : (toAlg.map h).arrow = h.toFun := rfl
-- #endregion

/-! ## Algebras of other monads -/

-- #region writer-m
/-- A value with a note from the monoid `N`. The note of the outer layer comes first. -/
def writer (N : Mon) : BindMonad (fun X => X × N.Carrier) where
  ret x := (x, N.one)
  bind m f := ((f m.1).1, N.mul m.2 (f m.1).2)
  ret_bind _ _ := Prod.ext rfl (N.one_mul _)
  bind_ret _ := Prod.ext rfl (N.mul_one _)
  bind_assoc _ _ _ := Prod.ext rfl (N.mul_assoc _ _ _)

abbrev writerM (N : Mon) : MonadOn (writer N).toJoin.functor := (writer N).toJoin.toMonadOn

example (N : Mon) (X : Type) (x : X) (inner outer : N.Carrier) :
    (writerM N).μ.app X ((x, inner), outer) = (x, N.mul outer inner) := rfl
-- #endregion

-- #region writer-algebra
/-- An algebra of the writer monad is an action of `N`: read `σ (x, n)` as `n • x`. -/
theorem writer_algebra (N : Mon) {X : Type} (σ : X × N.Carrier → X) :
    IsAlgebra (writerM N) ⟨X, σ⟩ ↔
      (∀ x, σ (x, N.one) = x) ∧                                       -- e • x = x
      (∀ x n k, σ (x, N.mul n k) = σ (σ (x, k), n)) := by             -- (n k) • x = n • (k • x)
  constructor
  · intro h
    exact ⟨fun x => congrFun h.unit x,
      fun x n k => (congrFun h.mult ((x, k), n)).trans
        (congrArg (fun z => σ (σ (x, k), z)) (N.mul_one n))⟩
  · intro ⟨one, mul⟩
    refine ⟨funext one, funext fun ((x, k), n) => ?_⟩
    exact (mul x n k).trans (congrArg (fun z => σ (σ (x, k), z)) (N.mul_one n).symm)
-- #endregion

/-! ## The Eilenberg-Moore category and its two functors -/

section
variable {C : Type u} [Category.{u, v} C] {T : Functor C C}

-- #region inclusion
/-- Drop the proof of the laws. The arrows stay exactly the same: a full subcategory. -/
def inclusion (m : MonadOn T) : Functor (EM m) (Algebra T) where
  obj a := a.alg
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

example (m : MonadOn T) (a b : EM m) : (a ⟶ b) = (a.alg ⟶ b.alg) := rfl
-- #endregion

-- #region forget
/-- `Uᵀ`: keep the carrier, forget the evaluator. An arrow stays the arrow it is. -/
def forgetT (m : MonadOn T) : Functor (EM m) C where
  obj a := a.alg.carrier
  map f := f.arrow
  map_id _ := rfl
  map_comp _ _ := rfl
-- #endregion

-- #region free
/-- The free algebra on `a`. Its two laws are two of the three laws of the monad. -/
def freeAlg (m : MonadOn T) (a : C) : EM m where
  alg  := ⟨T.obj a, m.μ.app a⟩
  laws := { unit := m.left_unit a             -- μ ∘ η at T a  =  id
            mult := m.assoc a }               -- μ ∘ μ at T a  =  μ ∘ T μ

/-- `Fᵀ`: the free algebra on objects, and `T` itself on arrows. -/
def freeT (m : MonadOn T) : Functor C (EM m) where
  obj := freeAlg m
  map f := ⟨T.map f, m.μ.naturality f⟩        -- an arrow of algebras, because μ is natural
  map_id a := Algebra.Hom.ext (T.map_id a)
  map_comp g f := Algebra.Hom.ext (T.map_comp g f)
-- #endregion

-- #region counit
/-- The evaluator `σ` of an algebra is itself an arrow of algebras, from the free one. -/
def evalT (m : MonadOn T) (a : EM m) : freeAlg m a.alg.carrier ⟶ a where
  arrow := a.alg.act
  comm  := a.laws.mult                        -- the second law, read as a square
-- #endregion

-- #region adjunction
/-- Every monad has an adjunction. Each field is one law that we already have. -/
def emAdj (m : MonadOn T) : Adjunction (freeT m) (forgetT m) where
  unit   := { app := m.η.app
              naturality := m.η.naturality }                      -- η is natural
  counit := { app := evalT m
              naturality := fun f => Algebra.Hom.ext f.comm }     -- what "arrow of algebras" means
  triangle_left a  := Algebra.Hom.ext (m.right_unit a)            -- μ ∘ T η = id, a law of the monad
  triangle_right a := a.laws.unit                                 -- σ ∘ η = id, a law of the algebra
-- #endregion
end

-- #region free-on-lists
/-- For lists, the free algebra is the free monoid of II 3.2 … -/
theorem free_is_lists (X : Type) : toMon.obj (freeAlg listM X) = lists X :=
  Mon.ext (funext fun (xs : List X) => funext fun (ys : List X) =>
    congrArg (fun zs => xs ++ zs) (List.append_nil ys)) rfl

/-- … and the counit at the numbers with `+` adds up a list. -/
def numbers : EM listM := toAlg.obj natAdd

example : (evalT listM numbers).arrow ([2, 3, 4] : List Nat) = (9 : Nat) := rfl
example : (freeAlg listM Nat).alg.act ([[2, 3], [], [4]] : List (List Nat)) = [2, 3, 4] := rfl
example : ((freeT listM).map (A := Nat) (B := Nat) (· + 1)).arrow ([2, 3] : List Nat) = [3, 4] := rfl
-- #endregion

/-! ## For the exercises -/

-- #region constant
/-- The monad that keeps nothing: `T X` has one element, whatever `X` is. -/
def forgetAll : BindMonad (fun _ => Unit) where
  ret _ := ()
  bind _ _ := ()
  ret_bind _ _ := rfl
  bind_ret _ := rfl
  bind_assoc _ _ _ := rfl

abbrev forgetAllM : MonadOn forgetAll.toJoin.functor := forgetAll.toJoin.toMonadOn
-- #endregion

-- #region first-only
/-- A wrong way to flatten: keep the first inner list, and drop the others. -/
def firstOnly {X : Type} : List (List X) → List X
  | []      => []
  | xs :: _ => xs

example : firstOnly [[1, 2], [3]] = [1, 2] := rfl
-- #endregion

end Cats.III.L4_2
