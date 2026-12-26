/-
Lecture III 2.1: EXERCISES. Replace each `sorry` with a proof or a definition.

Open the `lean/` folder in an editor with Lean support, or run `lake build` in it.
A finished exercise makes the "declaration uses `sorry`" warning disappear.

From `Defs.lean` and the shared files:
  `β.vcomp α`          vertical composition, "β after α": the dot β above the dot α
  `β.hcomp α`          horizontal composition: the dot β to the left of the dot α
  `first : listF ⇒ optionF`, `toList : optionF ⇒ listF`, `rev`, `tail`, `flat`, `flatO`, `both`
  `Pic F G`            pictures, made with `.strings F`, `.dot α`, `.above q p`, `.beside q p`
  `p.meaning`          the natural transformation that a picture stands for
  `opF F`              the functor `F` between the opposite categories

Tactics and facts that are enough for this file:
  `NatTrans.ext fun a => …`   two natural transformations are equal if all components are
  `congrArg (fun α => α.app Nat xs) h`   from `h : α = β` get the equation of the values at `xs`
  `exact absurd h (by decide)`   finish when `h` is a false equation between concrete lists
  `cases h`            also closes a goal when `h` says that two different constructors are equal
-/
import Cats.III.L2_1.Defs
namespace Cats.III.L2_1.Exercises
open Cats Cats.I.L9_2 Cats.III.L2_1

universe u₁ v₁ u₂ v₂

variable {C : Type u₁} [Category.{u₁, v₁} C] {D : Type u₂} [Category.{u₂, v₂} D]

/-! ### Dots that do nothing -/

-- #region erase
theorem erase_above {F G : Functor C D} (α : NatTrans F G) : (NatTrans.id G).vcomp α = α := by
  sorry

theorem erase_below {F G : Functor C D} (α : NatTrans F G) : α.vcomp (NatTrans.id F) = α := by
  sorry
-- #endregion

-- #region same_meaning
/-- An extra stretch of string on top changes the drawing, not the meaning. -/
theorem same_meaning {F G : Functor Type Type} (p : Pic F G) :
    (Pic.above (.strings G) p).meaning = p.meaning := by
  sorry

theorem not_same_picture {F G : Functor Type Type} (α : NatTrans F G) :
    Pic.above (.strings G) (.dot α) ≠ .dot α := by
  sorry
-- #endregion

/-! ### Dots on one string -/

-- #region no_swap
theorem no_swap : rev.vcomp tail ≠ tail.vcomp rev := by
  sorry
-- #endregion

/-! ### Same ends -/

-- #region same_ends
/-- Join the two strings first, then use `first`. -/
def flatThenFirst : Pic (listF.comp listF) optionF :=
  sorry

/-- Use `first` on both strings, then join them with `flatO`. -/
def firstThenFlat : Pic (listF.comp listF) optionF :=
  sorry

theorem different_meanings : flatThenFirst.meaning ≠ firstThenFlat.meaning := by
  sorry
-- #endregion

/-! ### One drawing, several expressions -/

-- #region one_drawing
/-- The right dot in the lower layer. -/
theorem right_dot_first {F F' G G' : Functor Type Type} (β : NatTrans G G') (α : NatTrans F F') :
    (Pic.above (.beside (.dot β) (.strings F')) (.beside (.strings G) (.dot α))).meaning
      = (Pic.beside (.dot β) (.dot α)).meaning := by
  sorry

/-- The left dot in the lower layer. -/
theorem left_dot_first {F F' G G' : Functor Type Type} (β : NatTrans G G') (α : NatTrans F F') :
    (Pic.above (.beside (.strings G') (.dot α)) (.beside (.dot β) (.strings F))).meaning
      = (Pic.beside (.dot β) (.dot α)).meaning := by
  sorry
-- #endregion

/-! ### Crossing -/

-- #region crossing
theorem skipGaps_map {A B : Type} (f : A → B) (ms : List (Option A)) :
    skipGaps (ms.map (Option.map f)) = (skipGaps ms).map (List.map f) := by
  sorry

def skip : NatTrans (listF.comp optionF) (optionF.comp listF) where
  app _ := skipGaps
  naturality f := by funext ms; exact (skipGaps_map f ms).symm

theorem two_crossings : strict ≠ skip := by
  sorry
-- #endregion

/-! ### Upside down -/

-- #region flip
/-- The same components, now read in `Op D`: the transformation runs the other way. -/
def opN {F G : Functor C D} (α : NatTrans F G) : NatTrans (opF G) (opF F) where
  app a := sorry
  naturality f := sorry

theorem opN_vcomp {F G H : Functor C D} (β : NatTrans G H) (α : NatTrans F G) :
    opN (β.vcomp α) = (opN α).vcomp (opN β) := by
  sorry
-- #endregion

end Cats.III.L2_1.Exercises
