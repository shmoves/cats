/-
Lecture III 5.2: solutions of the Lean exercises.
-/
import Cats.III.L5_2.Defs
namespace Cats.III.L5_2.Solutions
open Cats
open Cats.II.L3_2 (Mon MonHom fold lists)
open Cats.III.L5_1 (Pow none' one' pair triple pow_two pow_zero)

-- #region zero_terminal
/-- In every theory there is exactly one arrow `n → 0`. -/
def toZero (T : LawvereTheory) (n : Nat) : T.Arr n 0 := T.tuple fun i => i.elim0

theorem only_toZero (T : LawvereTheory) {n : Nat} (f g : T.Arr n 0) : f = g :=
  T.unique f g fun i => i.elim0
-- #endregion

-- #region swap_swap
/-- Swapping twice is the identity, in every theory. -/
theorem swap_swap (T : LawvereTheory) : T.after (T.wire swap) (T.wire swap) = T.one 2 := by
  rw [← T.wire_after, ← T.wire_id]
  exact congrArg T.wire (funext fun | 0 => rfl | 1 => rfl)
-- #endregion

-- #region higher_law
/-- `((w·x)·y)·z` and `w·(x·(y·z))`, as composites 4 → 3 → 2 → 1. -/
def firstOfFour : monTheory.Arr 4 3 := fun | 0 => [0, 1] | 1 => [2] | 2 => [3]
def lastOfFour  : monTheory.Arr 4 3 := fun | 0 => [0] | 1 => [1] | 2 => [2, 3]

theorem four_in_theory :
    monTheory.after mulArr (monTheory.after mulId firstOfFour)
      = monTheory.after mulArr (monTheory.after idMul lastOfFour) := rfl
-- #endregion

-- #region generic
/-- A program that uses only the unit and the product, so it works in every monoid. -/
def sandwich (M : Mon) (x y : M.Carrier) : M.Carrier :=
  M.mul (M.mul x M.one) (M.mul y (M.mul M.one x))

/-- The word of the program: run it in the monoid of lists, on the two letters. -/
def sandwichWord : Word 2 := sandwich (lists (Fin 2)) [0] [1]

example : sandwichWord = [0, 1, 0] := rfl

/-- In every monoid, the program does what its word says. -/
theorem sandwich_is_word (M : Mon) (x y : M.Carrier) :
    sandwich M x y = fold M (pair x y) sandwichWord := by
  show M.mul (M.mul x M.one) (M.mul y (M.mul M.one x)) = M.mul x (M.mul y (M.mul x M.one))
  rw [M.mul_one, M.one_mul]
-- #endregion

-- #region hom_of_nat
/-- A natural transformation between two models is a homomorphism of their monoids. -/
def homOfNat {M N : Model monTheory} (α : NatTrans M.F N.F) :
    MonHom (monOfModel M) (monOfModel N) where
  toFun := α.app ⟨1⟩
  map_one := (nat_act α unitArr none').trans (congrArg (N.act unitArr) (pow_zero _))
  map_mul x y := (nat_act α mulArr (pair x y)).trans (congrArg (N.act mulArr) (pow_two _))
-- #endregion

-- #region pointed
/-- The theory of sets with a chosen point. An operation with `m` inputs returns one of
the inputs, or the point. -/
def pointedTheory : LawvereTheory where
  Arr m n    := Fin n → Option (Fin m)
  one _      := fun i => some i
  after g f  := fun i => (g i).bind f
  one_after _ := rfl
  after_one f := funext fun i => by cases f i <;> rfl
  assoc h g f := funext fun i => Option.bind_assoc (h i) g f
  wire f     := fun i => some (f i)
  wire_id _  := rfl
  wire_after _ _ := rfl
  tuple f    := fun i => f i 0
  proj_tuple _ _ := funext fun | 0 => rfl
  unique _ _ e := funext fun i => congrFun (e i) 0
-- #endregion

-- #region yoneda_free
/-- An arrow of models out of the free one is known from its value at the identity. -/
theorem yoneda_free (T : LawvereTheory) {n : Nat} (M : Model T)
    (α : NatTrans (freeModel T n).F M.F) {m : Nat} (g : T.Arr n m) :
    α.app ⟨m⟩ g = M.F.map (A := ⟨n⟩) (B := ⟨m⟩) g (α.app ⟨n⟩ (T.one n)) := by
  have square := congrFun (α.naturality (A := ⟨n⟩) (B := ⟨m⟩) g) (T.one n)
  exact (congrArg (α.app ⟨m⟩) (T.after_one g)).symm.trans square.symm

/-- And every element of `M n` is the value of one. -/
def fromElement (T : LawvereTheory) {n : Nat} (M : Model T) (p : M.F.obj ⟨n⟩) :
    NatTrans (freeModel T n).F M.F where
  app a := fun g => M.F.map (A := ⟨n⟩) (B := a) g p
  naturality f := funext fun g => (congrFun (M.F.map_comp f g) p).symm
-- #endregion

end Cats.III.L5_2.Solutions
