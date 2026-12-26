/-
Lecture III 3.1: Adjunctions and monads. Definitions used by the chapter and the exercises.
Whiskering and sliding are in `Cats/Horizontal.lean`, `Adjunction` is in `Cats/Adjunction.lean`,
`monadOf` and the adjunctions for lists are in `Cats/II/L6_2`, currying is in `Cats/II/L6_1`.
-/
import Cats.Horizontal
import Cats.II.L6_2.Defs
namespace Cats.III.L3_1
open Cats
open Cats.I.L10_1 (State listJoin)
open Cats.II.L3_2 (Mon MonHom lists eval U)
open Cats.II.L5_2 (Pointed addDefault dropDefault optionAdj costF rollsF shopAdj NatLe
  eta eps eta_natural eps_natural triangle_L triangle_R)
open Cats.II.L6_1 (pick times power curryAdjunction)
open Cats.II.L6_2 (F freeForget monadOf)

universe u₁ v₁ u₂ v₂ u₃ v₃

variable {B : Type u₃} [Category.{u₃, v₃} B] {C : Type u₁} [Category.{u₁, v₁} C]
  {D : Type u₂} [Category.{u₂, v₂} D]

/-! ## Naturality is the price of composing side by side -/

-- #region family
/-- One arrow for every object, and no condition. -/
def Family (G G' : Functor C D) : Type (max u₁ v₂) := (x : C) → (G.obj x ⟶ G'.obj x)

/-- Families can be stacked. Nothing has to be checked. -/
def Family.above {F G H : Functor C D} (β : Family G H) (α : Family F G) : Family F H :=
  fun x => β x ⊚ α x
-- #endregion

-- #region slides-past
/-- The two routes agree: the family `β` may slide past the dot `α` on the string to its right. -/
def SlidesPast {E : Type u₂} [Category.{u₂, v₂} E] {G G' : Functor D E} {F F' : Functor C D}
    (β : Family G G') (α : NatTrans F F') : Prop :=
  ∀ a : C, β (F'.obj a) ⊚ G.map (α.app a) = G'.map (α.app a) ⊚ β (F.obj a)
-- #endregion

-- #region arrow-as-dot
/-- An arrow is a dot between two functors that start in the category with one object. -/
def dot {x y : C} (h : x ⟶ y) : NatTrans (pick x) (pick y) where
  app _ := h
  naturality _ := by
    show 𝟙 y ⊚ h = h ⊚ 𝟙 x
    rw [Category.id_comp, Category.comp_id]
-- #endregion

-- #region sorting
/-- Sorting numbers: put each entry into its place. -/
def put (x : Nat) : List Nat → List Nat
  | []      => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: put x ys
def sort (xs : List Nat) : List Nat := xs.foldr put []

-- It slides past "add 1" here, and not past "subtract from 10".
#guard sort ([3, 1, 2].map (· + 1)) == (sort [3, 1, 2]).map (· + 1)
#guard sort ([3, 1, 2].map (10 - ·)) == [7, 8, 9]
#guard (sort [3, 1, 2]).map (10 - ·) == [9, 8, 7]
-- #endregion

/-! ## Cup, cap and the two snakes -/

section snakes
variable {L : Functor C D} {R : Functor D C}

-- #region snakes
variable (adj : Adjunction L R)

/-- The snake of `R`: first the cup on the left of `R`, then the cap on its right. -/
theorem snake_R :
    (whiskerLeft R adj.counit).vcomp (whiskerRight adj.unit R) = NatTrans.id R :=
  NatTrans.ext adj.triangle_right

/-- The snake of `L`: first the cup on the right of `L`, then the cap on its left. -/
theorem snake_L :
    (whiskerRight adj.counit L).vcomp (whiskerLeft L adj.unit) = NatTrans.id L :=
  NatTrans.ext adj.triangle_left
-- #endregion

-- #region of-snakes
/-- And back: a cup and a cap with the two snakes are an adjunction. Nothing else is needed. -/
def ofSnakes (cup : NatTrans (Functor.id C) (R.comp L)) (cap : NatTrans (L.comp R) (Functor.id D))
    (sL : (whiskerRight cap L).vcomp (whiskerLeft L cup) = NatTrans.id L)
    (sR : (whiskerLeft R cap).vcomp (whiskerRight cup R) = NatTrans.id R) : Adjunction L R where
  unit := cup
  counit := cap
  triangle_left c  := congrArg (fun α => α.app c) sL
  triangle_right d := congrArg (fun α => α.app d) sR
-- #endregion
end snakes

-- #region snake-values
/-- The snake of `L` for the free monoid. Cup: wrap every entry. Cap: join. -/
example : (F.map ((freeForget.unit.app Nat) : Nat → List Nat)).toFun ([1, 2] : List Nat) = [[1], [2]] := rfl
example : (eval (lists Nat)).toFun [[1], [2]] = [1, 2] := rfl

/-- The snake of `R`, at the monoid of lists. Cup: wrap the whole. Cap: join. -/
example : (freeForget.unit.app (List Nat) : List Nat → List (List Nat)) [1, 2] = [[1, 2]] := rfl
example : (eval (lists Nat)).toFun [[1, 2]] = [1, 2] := rfl
-- #endregion

-- #region double-cup
/-- Another cup with the right ends: two copies. It is natural, and both snakes fail. -/
def twice : NatTrans (Functor.id Type) (U.comp F) where
  app _ := fun x => [x, x]
  naturality _ := rfl

example : (F.map (twice.app Nat : Nat → List Nat)).toFun ([1, 2] : List Nat) = [[1, 1], [2, 2]] := rfl
example : (eval (lists Nat)).toFun [[1, 1], [2, 2]] = [1, 1, 2, 2] := rfl      -- and not [1, 2]
-- #endregion

/-! ## Bending -/

section bending
variable {L : Functor C D} {R : Functor D C} (adj : Adjunction L R)

-- #region bend
variable {A : Functor B C} {K : Functor B D}

/-- Bend the string `L` of an input over to the output, where it is called `R`: use the cup. -/
def bend (f : NatTrans (L.comp A) K) : NatTrans A (R.comp K) :=
  (whiskerLeft R f).vcomp (whiskerRight adj.unit A)

/-- Bend it back: use the cap. -/
def unbend (g : NatTrans A (R.comp K)) : NatTrans (L.comp A) K :=
  (whiskerRight adj.counit K).vcomp (whiskerLeft L g)
-- #endregion

-- #region unbend-bend
/-- Bend and bend back: one slide, one pull. -/
theorem unbend_bend (f : NatTrans (L.comp A) K) : unbend adj (bend adj f) = f :=
  -- the cup, and the cap at two heights: above the dot `f`, and below it
  let cup : NatTrans (L.comp A) (L.comp (R.comp (L.comp A))) := whiskerLeft L (whiskerRight adj.unit A)
  let capAbove : NatTrans (L.comp (R.comp K)) K := whiskerRight adj.counit K
  let capBelow : NatTrans (L.comp (R.comp (L.comp A))) (L.comp A) := whiskerRight adj.counit (L.comp A)
  have slid : capAbove.vcomp (whiskerLeft L (whiskerLeft R f)) = f.vcomp capBelow := slide adj.counit f
  have pulled : capBelow.vcomp cup = NatTrans.id (L.comp A) :=
    congrArg (fun α => whiskerRight α A) (snake_L adj)
  calc unbend adj (bend adj f)
    _ = (capAbove.vcomp (whiskerLeft L (whiskerLeft R f))).vcomp cup :=     -- one dot on each level
          NatTrans.ext fun b =>
            (congrArg (fun k => eps adj (K.obj b) ⊚ k) (L.map_comp _ _)).trans (Category.assoc _ _ _).symm
    _ = (f.vcomp capBelow).vcomp cup         := by rw [slid]                             -- slide
    _ = f.vcomp (capBelow.vcomp cup)         := NatTrans.ext fun _ => Category.assoc _ _ _
    _ = f.vcomp (NatTrans.id (L.comp A))     := by rw [pulled]                           -- pull
    _ = f                                    := NatTrans.ext fun _ => Category.comp_id _
-- #endregion
end bending

-- #region bend-objects
/-- With `A` and `K` two single objects, bending is the translation of Lecture II 5.2. -/
example {L : Functor C D} {R : Functor D C} (adj : Adjunction L R) {a : C} {b : D}
    (f : L.obj a ⟶ b) : a ⟶ R.obj b := R.map f ⊚ eta adj a
-- #endregion

/-! ## The monad of an adjunction, in pictures -/

section monad
variable {L : Functor C D} {R : Functor D C} (adj : Adjunction L R)

-- #region mult
/-- The multiplication: a cap between two bare strings, `R ⋆ ε ⋆ L`. -/
def mult : NatTrans ((R.comp L).comp (R.comp L)) (R.comp L) :=
  whiskerLeft R (whiskerRight adj.counit L)

example (a : C) : (mult adj).app a = R.map (adj.counit.app (L.obj a)) := rfl
example (a : C) : (mult adj).app a = (monadOf adj).μ.app a := rfl        -- the μ of Lecture II 6.2
-- #endregion

-- #region comult
/-- On the other side: a cup between two bare strings, `L ⋆ η ⋆ R`. -/
def comult : NatTrans (L.comp R) ((L.comp R).comp (L.comp R)) :=
  whiskerLeft L (whiskerRight adj.unit R)
-- #endregion
end monad

-- #region mult-values
/-- For the free monoid the cap multiplies out in the monoid of lists: `[1, 2] ++ [3] ++ []`. -/
example : ((mult freeForget).app Nat : List (List Nat) → List Nat) [[1, 2], [3], []] = [1, 2, 3] := rfl

/-- For currying the cap calls a function. Below: a computation that returns a computation. -/
def inner (n : Nat) : State Nat String := fun t => (s!"{n} and {t}", t + 1)
def outer : State Nat (State Nat String) := fun s => (inner s, s + 10)

example : outer 5 = (inner 5, 15) := rfl
example : ((mult (curryAdjunction Nat)).app String : State Nat (State Nat String) → State Nat String)
    outer 5 = ("5 and 15", 16) := rfl
-- #endregion

-- #region flat-map
/-- `flatMap` is not the multiplication. It is `map`, and then the multiplication. -/
example (f : Nat → List Nat) (xs : List Nat) : xs.flatMap f = (xs.map f).flatten := rfl
example : [1, 2, 3].flatMap (fun n => [n, 10 * n]) = [1, 10, 2, 20, 3, 30] := rfl
example : ([[1, 2], [3]] : List (List Nat)).flatten = [1, 2, 3] := rfl
-- #endregion

end Cats.III.L3_1
