/-
Lecture III 2.1: SOLUTIONS.
-/
import Cats.III.L2_1.Defs
namespace Cats.III.L2_1.Solutions
open Cats Cats.I.L9_2 Cats.III.L2_1

universe u₁ v₁ u₂ v₂

variable {C : Type u₁} [Category.{u₁, v₁} C] {D : Type u₂} [Category.{u₂, v₂} D]

/-! ### Dots that do nothing -/

-- #region erase
theorem erase_above {F G : Functor C D} (α : NatTrans F G) : (NatTrans.id G).vcomp α = α :=
  NatTrans.ext fun a => Category.id_comp (α.app a)

theorem erase_below {F G : Functor C D} (α : NatTrans F G) : α.vcomp (NatTrans.id F) = α :=
  NatTrans.ext fun a => Category.comp_id (α.app a)
-- #endregion

-- #region same_meaning
theorem same_meaning {F G : Functor Type Type} (p : Pic F G) :
    (Pic.above (.strings G) p).meaning = p.meaning :=
  erase_above p.meaning

theorem not_same_picture {F G : Functor Type Type} (α : NatTrans F G) :
    Pic.above (.strings G) (.dot α) ≠ .dot α := by
  intro h
  cases h
-- #endregion

/-! ### Dots on one string -/

-- #region no_swap
theorem no_swap : rev.vcomp tail ≠ tail.vcomp rev := by
  intro h
  have h' := congrArg (fun α => α.app Nat [1, 2, 3]) h
  exact absurd h' (by decide : ¬ [3, 2] = [2, 1])
-- #endregion

/-! ### Same ends -/

-- #region same_ends
def flatThenFirst : Pic (listF.comp listF) optionF :=
  .above (.dot first) (.dot flat)

def firstThenFlat : Pic (listF.comp listF) optionF :=
  .above (.dot flatO) (.beside (.dot first) (.dot first))

theorem different_meanings : flatThenFirst.meaning ≠ firstThenFlat.meaning := by
  intro h
  have h' := congrArg (fun α => α.app Nat [[], [7]]) h
  exact absurd h' (by decide : ¬ some 7 = (none : Option Nat))
-- #endregion

/-! ### Crossing -/

-- #region crossing
theorem skipGaps_map {A B : Type} (f : A → B) (ms : List (Option A)) :
    skipGaps (ms.map (Option.map f)) = (skipGaps ms).map (List.map f) := by
  show some _ = some _
  congr 1
  induction ms with
  | nil => rfl
  | cons m rest ih =>
    cases m with
    | none => exact ih
    | some a => exact congrArg (f a :: ·) ih

def skip : NatTrans (listF.comp optionF) (optionF.comp listF) where
  app _ := skipGaps
  naturality f := by funext ms; exact (skipGaps_map f ms).symm

theorem two_crossings : strict ≠ skip := by
  intro h
  have h' := congrArg (fun α => α.app Nat [some 1, none]) h
  exact absurd h' (by decide : ¬ (none : Option (List Nat)) = some [1])
-- #endregion

/-! ### Upside down -/

-- #region flip
/-- The same components, now read in `Op D`: the transformation runs the other way. -/
def opN {F G : Functor C D} (α : NatTrans F G) : NatTrans (opF G) (opF F) where
  app a := α.app a.unop
  naturality f := (α.naturality f).symm

theorem opN_vcomp {F G H : Functor C D} (β : NatTrans G H) (α : NatTrans F G) :
    opN (β.vcomp α) = (opN α).vcomp (opN β) := rfl
-- #endregion

end Cats.III.L2_1.Solutions
