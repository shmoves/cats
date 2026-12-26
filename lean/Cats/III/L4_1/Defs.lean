/-
Lecture III 4.1: Monad algebras, part 2. Definitions used by the chapter and the exercises.
Whiskering and sliding are in `Cats/Horizontal.lean`, `Algebra` is in `Cats/Algebra.lean`,
`IsAlgebra` (the two laws) is in `Cats/II/L9_2`, `first` and `listF` are in `Cats/I/L9_2`.
-/
import Cats.Horizontal
import Cats.MonadAlgebra
import Cats.I.L9_2.Defs
namespace Cats.III.L4_1
open Cats
open Cats.I.L9_2 (listF optionF first)
open Cats.I.L10_1 (MonadOn listMonad listJoin)
open Cats.II.L9_2 (IsAlgebra listM)

universe u₁ v₁ u₂ v₂ u₃ v₃ w

/-! ## Shift and lift -/

section rules
variable {C : Type u₁} [Category.{u₁, v₁} C] {D : Type u₂} [Category.{u₂, v₂} D]
  {E : Type u₃} [Category.{u₃, v₃} E]

-- #region two-rules
/-- `F` on the right: the same family, taken at the object `F a`. -/
example (F : Functor C D) {G G' : Functor D E} (α : NatTrans G G') (a : C) :
    (whiskerRight α F).app a = α.app (F.obj a) := rfl

/-- `F` on the left: the arrow at `a`, sent through `F`. -/
example (F : Functor D E) {G G' : Functor C D} (α : NatTrans G G') (a : C) :
    (whiskerLeft F α).app a = F.map (α.app a) := rfl
-- #endregion
end rules

-- #region rules-values
/-- Lists of lists. `shifted` works on the outer list, `lifted` on every inner one. -/
def shifted : List (List Nat) → Option (List Nat) := (whiskerRight first listF).app Nat
def lifted  : List (List Nat) → List (Option Nat) := (whiskerLeft listF first).app Nat

#guard shifted [[1, 2], [], [3]] == some [1, 2]
#guard lifted  [[1, 2], [], [3]] == [some 1, none, some 3]

example : shifted = first.app (List Nat) := rfl             -- another type, and no `map`
example : lifted  = List.map (first.app Nat) := rfl         -- the same type, and a `map`
-- #endregion

-- #region mu-values
/-- The multiplication of the list monad on three layers. -/
def joinOuter : List (List (List Nat)) → List (List Nat) :=
  (whiskerRight listM.μ listMonad.functor).app Nat
def joinInner : List (List (List Nat)) → List (List Nat) :=
  (whiskerLeft listMonad.functor listM.μ).app Nat

#guard joinOuter [[[1], [2]], [[3]]] == [[1], [2], [3]]
#guard joinInner [[[1], [2]], [[3]]] == [[1, 2], [3]]
-- #endregion

/-! ## An object as a functor -/

section points
variable {C : Type u₁} [Category.{u₁, v₁} C] {D : Type u₂} [Category.{u₂, v₂} D]

-- #region star
/-- The category `∗`: one object, and only its identity. -/
inductive Star where
  | star

instance : Category.{0, 0} Star where
  Hom _ _ := Unit
  id _ := ()
  comp _ _ := ()
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl
-- #endregion

-- #region point
/-- The object `a`, as a functor `∗ → C`. -/
def point (a : C) : Functor Star C where
  obj _ := a
  map _ := 𝟙 a
  map_id _ := rfl
  map_comp _ _ := (Category.id_comp _).symm

/-- The arrow `f`, as a natural transformation between two such functors. -/
def dot {a b : C} (f : a ⟶ b) : NatTrans (point a) (point b) where
  app _ := f
  naturality _ := by
    show 𝟙 b ⊚ f = f ⊚ 𝟙 a
    rw [Category.id_comp, Category.comp_id]
-- #endregion

-- #region component-is-whisker
/-- Taking a component is a shift by the object. -/
example {G G' : Functor C D} (α : NatTrans G G') (a : C) :
    (whiskerRight α (point a)).app .star = α.app a := rfl

/-- Applying a functor to an arrow is a lift. -/
example (F : Functor C D) {a b : C} (f : a ⟶ b) :
    (whiskerLeft F (dot f)).app .star = F.map f := rfl
-- #endregion

-- #region point-comp
/-- The strip `F a` is the object `F a` again. -/
theorem point_comp (F : Functor C D) (a : C) : F.comp (point a) = point (F.obj a) := by
  show Functor.mk _ _ _ _ = Functor.mk _ _ _ _
  congr
  funext _ _ _
  exact F.map_id a
-- #endregion

variable {T : Functor C C}

-- #region algebra-dot
/-- An algebra as a dot: the strings `T` and `a` come in, the string `a` goes out. -/
def evalDot (A : Algebra T) : NatTrans (T.comp (point A.carrier)) (point A.carrier) where
  app _ := A.act
  naturality _ := by
    show 𝟙 _ ⊚ A.act = A.act ⊚ T.map (𝟙 _)
    rw [T.map_id, Category.id_comp, Category.comp_id]
-- #endregion

-- #region laws-as-pictures
/-- The two laws, as equations between pictures. -/
structure PictureLaws (m : MonadOn T) (A : Algebra T) : Prop where
  unit : (evalDot A).vcomp (whiskerRight m.η (point A.carrier)) = NatTrans.id (point A.carrier)
  mult : (evalDot A).vcomp (whiskerRight m.μ (point A.carrier))
           = (evalDot A).vcomp (whiskerLeft T (evalDot A))

/-- They say the same as the two equations between arrows. -/
theorem picture_laws_iff (m : MonadOn T) (A : Algebra T) : PictureLaws m A ↔ IsAlgebra m A :=
  ⟨fun p => ⟨congrArg (fun α => α.app .star) p.unit, congrArg (fun α => α.app .star) p.mult⟩,
   fun h => ⟨NatTrans.ext fun _ => h.unit, NatTrans.ext fun _ => h.mult⟩⟩
-- #endregion
end points

/-! ## Evaluators of the lecture -/

-- #region lecture-evaluators
def third : List Nat → Nat | _ :: _ :: z :: _ => z | _ => 0
def secondInt : List Int → Int | _ :: y :: _ => y | _ => 0
def secondBool : List Bool → Bool | _ :: y :: _ => y | _ => true

#guard third [42] == 0                                          -- the first law fails
#guard third (listJoin [[], [1, 2, 3]]) == 3                    -- flatten first
#guard third ([[], [1, 2, 3]].map third) == 0                   -- inside first

#guard List.length [42] == 1                                    -- "length": the first law fails
#guard List.length (listJoin [[7, 7]]) == 2                     -- flatten first
#guard List.length ([[7, 7]].map List.length) == 1              -- inside first
-- #endregion

-- #region is-zero
/-- "Is it zero?" happens to be an arrow of algebras between the two. -/
def isZeroHom : (⟨Int, secondInt⟩ : Algebra listMonad.functor) ⟶ ⟨Bool, secondBool⟩ where
  arrow := fun n => decide (n = 0)
  comm  := by
    funext (xs : List Int)
    match xs with
    | []          => rfl          -- 0 is sent to `true`, the default on the other side
    | [_]         => rfl
    | _ :: _ :: _ => rfl

/-- "Is it not zero?" is no such arrow: the defaults do not match. -/
example : (secondInt [5] != 0) ≠ secondBool ([5].map (· != 0)) := by decide
-- #endregion

/-! ## A lamp and its switch -/

-- #region press
/-- A value, and the information whether the switch is still going to be pressed. -/
def pressF : Functor Type Type where
  obj A := A × Bool
  map f := fun p => (f p.1, p.2)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `η`: nothing pending. `μ`: two pending presses cancel. -/
def pressM : MonadOn pressF where
  η := { app := fun _ x => (x, false), naturality := fun _ => rfl }
  μ := { app := fun _ p => (p.1.1, xor p.1.2 p.2), naturality := fun _ => rfl }
  left_unit  _ := funext fun p => by cases p with | mk x k => cases k <;> rfl
  right_unit _ := funext fun p => by cases p with | mk x k => cases k <;> rfl
  assoc _ := funext fun p => by
    obtain ⟨⟨⟨x, i⟩, j⟩, k⟩ := p
    cases i <;> cases j <;> cases k <;> rfl
-- #endregion

-- #region sixteen
/-- An evaluator on a lamp (`true` is on), given by its four values. -/
structure Table where
  (onStay offStay onPress offPress : Bool)

def Table.eval (t : Table) : Bool × Bool → Bool
  | (true,  false) => t.onStay
  | (false, false) => t.offStay
  | (true,  true)  => t.onPress
  | (false, true)  => t.offPress

def bools : List Bool := [false, true]
def tables : List Table :=
  bools.flatMap fun a => bools.flatMap fun b => bools.flatMap fun c => bools.map fun d => ⟨a, b, c, d⟩

/-- The two laws, tested on all values. There are 2 and 8 of them. -/
def Table.unitOK (t : Table) : Bool := bools.all fun x => t.eval (x, false) == x
def Table.multOK (t : Table) : Bool :=
  bools.all fun x => bools.all fun i => bools.all fun j =>
    t.eval (x, xor i j) == t.eval (t.eval (x, i), j)

#guard tables.length == 16
#guard (tables.filter fun t =>  t.unitOK &&  t.multOK).length == 2
#guard (tables.filter fun t =>  t.unitOK && !t.multOK).length == 2
#guard (tables.filter fun t => !t.unitOK &&  t.multOK).length == 2
#guard (tables.filter fun t => !t.unitOK && !t.multOK).length == 10
-- #endregion

-- #region sixteen-laws
/-- The tests are the laws. -/
theorem unitOK_iff (t : Table) : t.unitOK = true ↔ ∀ x, t.eval (x, false) = x := by
  simp [Table.unitOK, bools]
theorem multOK_iff (t : Table) : t.multOK = true ↔
    ∀ x i j, t.eval (x, xor i j) = t.eval (t.eval (x, i), j) := by
  simp [Table.multOK, bools]

theorem fits_iff_table (t : Table) :
    IsAlgebra pressM ⟨Bool, t.eval⟩ ↔ t.unitOK = true ∧ t.multOK = true := by
  rw [unitOK_iff, multOK_iff]
  exact ⟨fun h => ⟨congrFun h.unit, fun x i j => congrFun h.mult ((x, i), j)⟩,
         fun h => ⟨funext h.1, funext fun p => h.2 p.1.1 p.1.2 p.2⟩⟩
-- #endregion

-- #region one-law-each
/-- "A press always turns the lamp on": only the first law. -/
def stuckOn : Table := { onStay := true, offStay := false, onPress := true, offPress := true }
/-- "Off, whatever happens": only the second law. -/
def alwaysOff : Table := { onStay := false, offStay := false, onPress := false, offPress := false }
/-- "A press changes the lamp": both laws. -/
def toggle : Table := { onStay := true, offStay := false, onPress := false, offPress := true }

example : stuckOn.unitOK = true ∧ stuckOn.multOK = false := by decide
example : alwaysOff.unitOK = false ∧ alwaysOff.multOK = true := by decide
example : IsAlgebra pressM ⟨Bool, toggle.eval⟩ := (fits_iff_table toggle).mpr (by decide)
-- #endregion

end Cats.III.L4_1
