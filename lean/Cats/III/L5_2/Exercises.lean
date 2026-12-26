/-
Lecture III 5.2: Lean exercises. Replace every `sorry`. Solutions are in `Solutions.lean`.
-/
import Cats.III.L5_2.Defs
namespace Cats.III.L5_2.Exercises
open Cats
open Cats.II.L3_2 (Mon MonHom fold lists)
open Cats.III.L5_1 (Pow none' one' pair triple pow_two pow_zero)

-- #region zero_terminal
/-- In every theory there is exactly one arrow `n → 0`. -/
def toZero (T : LawvereTheory) (n : Nat) : T.Arr n 0 := sorry

theorem only_toZero (T : LawvereTheory) {n : Nat} (f g : T.Arr n 0) : f = g :=
  sorry
-- #endregion

-- #region swap_swap
/-- Swapping twice is the identity, in every theory. -/
theorem swap_swap (T : LawvereTheory) : T.after (T.wire swap) (T.wire swap) = T.one 2 :=
  sorry
-- #endregion

-- #region higher_law
/-- `((w·x)·y)·z` and `w·(x·(y·z))`, as composites 4 → 3 → 2 → 1. -/
def firstOfFour : monTheory.Arr 4 3 := sorry
def lastOfFour  : monTheory.Arr 4 3 := sorry

theorem four_in_theory :
    monTheory.after mulArr (monTheory.after mulId firstOfFour)
      = monTheory.after mulArr (monTheory.after idMul lastOfFour) := sorry
-- #endregion

-- #region generic
/-- A program that uses only the unit and the product, so it works in every monoid. -/
def sandwich (M : Mon) (x y : M.Carrier) : M.Carrier :=
  M.mul (M.mul x M.one) (M.mul y (M.mul M.one x))

/-- The word of the program: run it in the monoid of lists, on the two letters. -/
def sandwichWord : Word 2 := sandwich (lists (Fin 2)) [0] [1]

example : sandwichWord = sorry := sorry

/-- In every monoid, the program does what its word says. -/
theorem sandwich_is_word (M : Mon) (x y : M.Carrier) :
    sandwich M x y = fold M (pair x y) sandwichWord :=
  sorry
-- #endregion

-- #region hom_of_nat
/-- A natural transformation between two models is a homomorphism of their monoids. -/
def homOfNat {M N : Model monTheory} (α : NatTrans M.F N.F) :
    MonHom (monOfModel M) (monOfModel N) where
  toFun := α.app ⟨1⟩
  map_one := sorry
  map_mul x y := sorry
-- #endregion

-- #region pointed
/-- The theory of sets with a chosen point. An operation with `m` inputs returns one of
the inputs, or the point. -/
def pointedTheory : LawvereTheory where
  Arr m n    := Fin n → Option (Fin m)
  one _      := sorry
  after g f  := sorry
  one_after _ := sorry
  after_one f := sorry
  assoc h g f := sorry
  wire f     := sorry
  wire_id _  := sorry
  wire_after _ _ := sorry
  tuple f    := sorry
  proj_tuple _ _ := sorry
  unique _ _ e := sorry
-- #endregion

-- #region yoneda_free
/-- An arrow of models out of the free one is known from its value at the identity. -/
theorem yoneda_free (T : LawvereTheory) {n : Nat} (M : Model T)
    (α : NatTrans (freeModel T n).F M.F) {m : Nat} (g : T.Arr n m) :
    α.app ⟨m⟩ g = M.F.map (A := ⟨n⟩) (B := ⟨m⟩) g (α.app ⟨n⟩ (T.one n)) :=
  sorry

/-- And every element of `M n` is the value of one. -/
def fromElement (T : LawvereTheory) {n : Nat} (M : Model T) (p : M.F.obj ⟨n⟩) :
    NatTrans (freeModel T n).F M.F where
  app a := sorry
  naturality f := sorry
-- #endregion

end Cats.III.L5_2.Exercises
