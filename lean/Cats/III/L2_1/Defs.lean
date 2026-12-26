/-
Lecture III 2.1: string diagrams, part 1. What a picture means.
Written from scratch; no Mathlib.
-/
import Cats.Horizontal
import Cats.I.L9_2.Defs
namespace Cats.III.L2_1
open Cats Cats.I.L9_2

universe u₁ v₁ u₂ v₂ u₃ v₃

variable {C : Type u₁} [Category.{u₁, v₁} C] {D : Type u₂} [Category.{u₂, v₂} D]
  {E : Type u₃} [Category.{u₃, v₃} E]

/-! ## A string, and a strip of two strings -/

-- #region strip-types
example : (optionF.comp listF).obj Nat = Option (List Nat) := rfl
example : (listF.comp optionF).obj Nat = List (Option Nat) := rfl
-- #endregion

-- #region one-string
/-- Nothing happens on a strip of two strings: the same as nothing happening on one string `G.comp F`. -/
theorem strip_is_one_string (G : Functor D E) (F : Functor C D) :
    (NatTrans.id G).hcomp (NatTrans.id F) = NatTrans.id (G.comp F) :=
  NatTrans.ext fun a => by
    show 𝟙 (G.obj (F.obj a)) ⊚ G.map (𝟙 (F.obj a)) = 𝟙 (G.obj (F.obj a))
    rw [G.map_id, Category.id_comp]
-- #endregion

/-! ## More repackagings, to have something to draw -/

-- #region rev-tail
def rev : NatTrans listF listF where
  app _ := fun xs => xs.reverse
  naturality f := by funext xs; exact List.map_reverse

def tail : NatTrans listF listF where
  app _ := fun xs => xs.tail
  naturality f := by funext xs; cases xs <;> rfl
-- #endregion

-- #region pair
/-- `A ↦ A × A`: a container with exactly two places. -/
def pairF : Functor Type Type where
  obj A := A × A
  map f := fun p => (f p.1, f p.2)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The two places as a list of length two. -/
def both : NatTrans pairF listF where
  app _ := fun p => [p.1, p.2]
  naturality _ := rfl
-- #endregion

-- #region joins
/-- Two strings `List` come in, one goes out. -/
def flat : NatTrans (listF.comp listF) listF where
  app _ := fun xss => xss.flatten
  naturality f := by funext xss; exact List.map_flatten

/-- Two strings `Option` come in, one goes out. -/
def flatO : NatTrans (optionF.comp optionF) optionF where
  app _ := fun m => m.join
  naturality f := by funext m; cases m <;> rfl
-- #endregion

/-! ## Vertical and horizontal composition, on values -/

-- #region vertical
/-- Read from the bottom up: `tail`, then `first`. This gives the second entry. -/
example : (first.vcomp tail).app Nat [5, 6, 7] = some 6 := rfl
example : (first.vcomp tail).app Nat [5] = none := rfl
-- #endregion

-- #region horizontal
/-- `both` on the left string, `first` on the right string. -/
example : (both.hcomp first).app Nat ([1, 2], []) = [some 1, none] := rfl

/-- The two routes, one step at a time. -/
example : pairF.map (first.app Nat) ([1, 2], []) = (some 1, none) := rfl
example : both.app (List Nat) ([1, 2], []) = [[1, 2], []] := rfl
-- #endregion

/-! ## What a picture means -/

-- #region pic
/-- A picture with the strip `F` at the bottom and the strip `G` at the top.
    To keep it short, all regions are the category of types. -/
inductive Pic : Functor Type Type → Functor Type Type → Type 1 where
  | strings (F : Functor Type Type) : Pic F F
  | dot {F G : Functor Type Type} (α : NatTrans F G) : Pic F G
  | above {F G H : Functor Type Type} (q : Pic G H) (p : Pic F G) : Pic F H
  | beside {F F' G G' : Functor Type Type} (q : Pic G G') (p : Pic F F') :
      Pic (G.comp F) (G'.comp F')
-- #endregion

-- #region meaning
/-- What a picture means: always one natural transformation, from the bottom strip to the top strip. -/
def Pic.meaning {F G : Functor Type Type} : Pic F G → NatTrans F G
  | .strings F  => NatTrans.id F
  | .dot α      => α
  | .above q p  => q.meaning.vcomp p.meaning
  | .beside q p => q.meaning.hcomp p.meaning
-- #endregion

-- #region pic-example
/-- From the bottom up: `first` on the right string, `toList` on the right string, `flat` on both. -/
def example₁ : Pic (listF.comp listF) listF :=
  .above (.dot flat)
    (.above (.beside (.strings listF) (.dot toList))
            (.beside (.strings listF) (.dot first)))

/-- The first entry of every row that has one. -/
example : example₁.meaning.app Nat [[1, 2], [], [3, 4, 5]] = [1, 3] := rfl
-- #endregion

/-! ## Strings that would cross -/

-- #region all-or-nothing
/-- One way to exchange `List` and `Option`: a single gap spoils the whole list. -/
def allOrNothing {A : Type} : List (Option A) → Option (List A)
  | []             => some []
  | none :: _      => none
  | some a :: rest => (allOrNothing rest).map (a :: ·)

theorem allOrNothing_map {A B : Type} (f : A → B) (ms : List (Option A)) :
    allOrNothing (ms.map (Option.map f)) = (allOrNothing ms).map (List.map f) := by
  induction ms with
  | nil => rfl
  | cons m rest ih =>
    cases m with
    | none => rfl
    | some a =>
      show (allOrNothing (rest.map (Option.map f))).map (f a :: ·) = _
      rw [ih]
      show _ = ((allOrNothing rest).map (a :: ·)).map (List.map f)
      cases allOrNothing rest <;> rfl

def strict : NatTrans (listF.comp optionF) (optionF.comp listF) where
  app _ := allOrNothing
  naturality f := by funext ms; exact (allOrNothing_map f ms).symm
-- #endregion

-- #region skip-gaps
/-- Another way: leave the gaps out. It never answers `none`. -/
def skipGaps {A : Type} (ms : List (Option A)) : Option (List A) := some (ms.filterMap id)
-- #endregion

/-! ## Turning a picture upside down -/

-- #region op-functor
/-- A functor also works between the opposite categories, in the *same* direction. -/
def opF (F : Functor C D) : Functor (Op C) (Op D) where
  obj a := ⟨F.obj a.unop⟩
  map f := F.map (A := _) (B := _) f
  map_id a := F.map_id a.unop
  map_comp g f := F.map_comp f g

/-- Composites stay in the same order. -/
theorem opF_comp (G : Functor D E) (F : Functor C D) : opF (G.comp F) = (opF G).comp (opF F) := rfl
-- #endregion

end Cats.III.L2_1
