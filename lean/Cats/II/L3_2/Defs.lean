/-
Lecture II 3.2: Free monoids. Definitions used by the chapter and the exercises.
-/
import Cats.Constructions
import Cats.I.L2_1.Defs
namespace Cats.II.L3_2
open Cats

/-! ## The category of monoids -/

-- #region mon
/-- A monoid: a type of elements, an operation, a unit, and the laws. -/
structure Mon where
  Carrier : Type
  mul : Carrier → Carrier → Carrier
  one : Carrier
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
-- #endregion

-- #region hom
/-- A homomorphism: a function on elements, and two proofs that it respects the structure. -/
structure MonHom (M N : Mon) where
  toFun : M.Carrier → N.Carrier
  map_one : toFun M.one = N.one
  map_mul : ∀ a b, toFun (M.mul a b) = N.mul (toFun a) (toFun b)
-- #endregion

-- #region hom-ext
/-- Two homomorphisms are equal as soon as their functions are. -/
theorem MonHom.ext {M N : Mon} {g h : MonHom M N} (e : g.toFun = h.toFun) : g = h := by
  cases g; cases h; cases e; rfl
-- #endregion

-- #region mon-category
/-- Objects: all monoids. Arrows: homomorphisms. -/
instance monCategory : Category Mon where
  Hom := MonHom
  id M := ⟨fun a => a, rfl, fun _ _ => rfl⟩
  comp g f :=
    { toFun := fun a => g.toFun (f.toFun a)
      map_one := by rw [f.map_one, g.map_one]
      map_mul := fun a b => by rw [f.map_mul, g.map_mul] }
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl
-- #endregion

-- #region forget
/-- The forgetful functor. It keeps the elements and the functions, and drops the rest. -/
def U : Functor Mon Type where
  obj M := M.Carrier
  map h := h.toFun
  map_id _ := rfl
  map_comp _ _ := rfl
-- #endregion

/-! ## Examples -/

-- #region examples
def natAdd : Mon := ⟨Nat, (· + ·), 0, Nat.zero_add, Nat.add_zero, Nat.add_assoc⟩
def natMul : Mon := ⟨Nat, (· * ·), 1, Nat.one_mul, Nat.mul_one, Nat.mul_assoc⟩
def boolAnd : Mon := ⟨Bool, (· && ·), true, Bool.true_and, Bool.and_true, Bool.and_assoc⟩
def boolOr : Mon := ⟨Bool, (· || ·), false, Bool.false_or, Bool.or_false, Bool.or_assoc⟩

/-- Lists with elements from `X`, joined with `++`. The unit is the empty list. -/
def lists (X : Type) : Mon :=
  ⟨List X, (· ++ ·), [], List.nil_append, List.append_nil, List.append_assoc⟩
-- #endregion

-- #region same-set
/-- Two different monoids that `U` cannot tell apart. -/
example : U.obj natAdd = U.obj natMul := rfl

/-- They are different: the units differ. -/
example : (natAdd.one : Nat) ≠ (natMul.one : Nat) := Nat.zero_ne_one
-- #endregion

/-! ## The universal property -/

-- #region is-free
/-- `F` with `p` is a free monoid on `X`. Here `p` and `q` are arrows of `Type`
(plain functions), while `h` is an arrow of `Mon`. `U.map h` brings it down to `Type`. -/
structure IsFree {X : Type} (F : Mon) (p : X ⟶ U.obj F) : Prop where
  factor : ∀ (N : Mon) (q : X ⟶ U.obj N), ∃ h : F ⟶ N, U.map h ⊚ p = q
  unique : ∀ (N : Mon) (g h : F ⟶ N), U.map g ⊚ p = U.map h ⊚ p → g = h
-- #endregion

-- #region single
/-- The generators inside the list monoid: `x` becomes the list with the one entry `x`. -/
def single (X : Type) : X ⟶ U.obj (lists X) :=
  fun x => [x]
-- #endregion

-- #region fold
/-- Replace every entry `x` by `q x`, every joint by the operation, and `[]` by the unit. -/
def fold {X : Type} (N : Mon) (q : X → N.Carrier) : List X → N.Carrier
  | []      => N.one
  | x :: xs => N.mul (q x) (fold N q xs)
-- #endregion

-- #region fold-foldr
/-- It is the library function `foldr`, with the operation and the unit taken from `N`. -/
theorem fold_eq_foldr {X : Type} (N : Mon) (q : X → N.Carrier) (xs : List X) :
    fold N q xs = xs.foldr (fun x rest => N.mul (q x) rest) N.one := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (N.mul (q x)) ih
-- #endregion

-- #region fold-values
def weight : Char → Nat
  | 'a' => 2
  | _   => 5

example : fold natAdd weight ['a', 'b', 'a'] = 2 + (5 + (2 + 0)) := rfl
example : fold natMul weight ['a', 'b', 'a'] = 2 * (5 * (2 * 1)) := rfl
example : fold boolAnd (fun c => c == 'a') ['a', 'b', 'a'] = false := rfl
example : fold (lists Char) (fun c => [c, '!']) ['a', 'b'] = ['a', '!', 'b', '!'] := rfl
-- #endregion

-- #region fold-append
theorem fold_append {X : Type} (N : Mon) (q : X → N.Carrier) (xs ys : List X) :
    fold N q (xs ++ ys) = N.mul (fold N q xs) (fold N q ys) := by
  induction xs with
  | nil => exact (N.one_mul _).symm                 -- unit law
  | cons x xs ih =>
    calc fold N q (x :: (xs ++ ys))
      _ = N.mul (q x) (fold N q (xs ++ ys)) := rfl
      _ = N.mul (q x) (N.mul (fold N q xs) (fold N q ys)) := by rw [ih]
      _ = N.mul (N.mul (q x) (fold N q xs)) (fold N q ys) := (N.mul_assoc _ _ _).symm
-- #endregion

-- #region fold-hom
/-- `fold` packed up as an arrow of `Mon`. -/
def foldHom {X : Type} (N : Mon) (q : X → N.Carrier) : lists X ⟶ N where
  toFun := fold N q
  map_one := rfl
  map_mul := fold_append N q
-- #endregion

-- #region lists-free
/-- Lists over `X` are a free monoid on `X`. -/
theorem lists_free (X : Type) : IsFree (lists X) (single X) where
  factor N q := ⟨foldHom N q, by
    funext x
    exact N.mul_one (q x)⟩                          -- fold [x] = q x · e
  unique N g h same := by
    apply MonHom.ext
    funext xs
    induction xs with
    | nil => exact g.map_one.trans h.map_one.symm   -- both send [] to the unit
    | cons x xs ih =>                               -- x :: xs is [x] ++ xs
      calc g.toFun (x :: xs)
        _ = N.mul (g.toFun [x]) (g.toFun xs) := g.map_mul [x] xs
        _ = N.mul (h.toFun [x]) (g.toFun xs) := congrArg (N.mul · _) (congrFun same x)
        _ = N.mul (h.toFun [x]) (h.toFun xs) := congrArg (N.mul _ ·) ih
        _ = h.toFun (x :: xs) := (h.map_mul [x] xs).symm
-- #endregion

-- #region not-free
/-- The numbers 1 and 2 as generators named `true` and `false`. -/
def oneTwo : Bool → Nat
  | true  => 1
  | false => 2

/-- `(ℕ, +)` is not free on 1 and 2, because of the extra equation 1 + 1 = 2. -/
theorem oneTwo_not_free : ¬ IsFree natAdd oneTwo := by
  intro free
  obtain ⟨h, hq⟩ := free.factor (lists Bool) (single Bool)
  have h1 : h.toFun (1 : Nat) = [true] := congrFun hq true
  have h2 : h.toFun (2 : Nat) = [false] := congrFun hq false
  have both : h.toFun (2 : Nat) = (lists Bool).mul (h.toFun (1 : Nat)) (h.toFun (1 : Nat)) :=
    h.map_mul (1 : Nat) (1 : Nat)                  -- since 2 = 1 + 1
  rw [h1, h2] at both
  have clash : [false] = [true, true] := both
  cases clash                                      -- the lists have different lengths
-- #endregion

/-! ## Quotients -/

-- #region eval
/-- Take *all* elements of `M` as generators, and multiply the list out. -/
def eval (M : Mon) : lists M.Carrier ⟶ M :=
  foldHom M (fun m => m)

/-- Every element is the value of a list: of the list that has only this entry. -/
theorem eval_surjective (M : Mon) (m : M.Carrier) : (eval M).toFun [m] = m :=
  M.mul_one m
-- #endregion

-- #region cong
/-- An equivalence relation that the operation respects. -/
structure Cong (M : Mon) where
  rel : M.Carrier → M.Carrier → Prop
  equiv : Equivalence rel
  mul : ∀ {a a' b b'}, rel a a' → rel b b' → rel (M.mul a b) (M.mul a' b')
-- #endregion

-- #region quot
/-- The quotient: the elements of `M`, with related ones declared equal. -/
def Cong.quot {M : Mon} (R : Cong M) : Mon :=
  let s : Setoid M.Carrier := ⟨R.rel, R.equiv⟩
  { Carrier := Quotient s
    mul := Quotient.lift₂ (fun a b => Quotient.mk s (M.mul a b))
      (fun _ _ _ _ ha hb => Quotient.sound (R.mul ha hb))
    one := Quotient.mk s M.one
    one_mul := fun a => Quotient.inductionOn a fun a => congrArg (Quotient.mk s) (M.one_mul a)
    mul_one := fun a => Quotient.inductionOn a fun a => congrArg (Quotient.mk s) (M.mul_one a)
    mul_assoc := fun a b c => Quotient.inductionOn₃ a b c fun a b c =>
      congrArg (Quotient.mk s) (M.mul_assoc a b c) }
-- #endregion

-- #region kernel
/-- What a homomorphism glues together: `a` and `b` are related if they have the same value. -/
def kernel {M N : Mon} (h : M ⟶ N) : Cong M where
  rel a b := h.toFun a = h.toFun b
  equiv := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩
  mul {a a' b b'} ha hb :=
    calc h.toFun (M.mul a b)
      _ = N.mul (h.toFun a) (h.toFun b) := h.map_mul a b
      _ = N.mul (h.toFun a') (h.toFun b') := by rw [ha, hb]
      _ = h.toFun (M.mul a' b') := (h.map_mul a' b').symm
-- #endregion

end Cats.II.L3_2
