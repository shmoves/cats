/-
Lecture 9.2: EXERCISES. Replace each `sorry` with a proof or a definition.

Open the `lean/` folder in VS Code (with the Lean 4 extension), or run `lake build` in it.
A finished exercise makes the "declaration uses `sorry`" warning disappear.

Useful:
  `β.naturality h`        for `h : X ⟶ Y`:  G'.map h ⊚ β.app X = β.app Y ⊚ G.map h
  `G.map_comp g f`        G.map (g ⊚ f) = G.map g ⊚ G.map f
  `Category.assoc h g f`  (h ⊚ g) ⊚ f = h ⊚ (g ⊚ f)
  `NatTrans.ext`          two natural transformations are equal if all components are
  `show …`                restate the goal in a form that is equal by unfolding definitions
-/
import Cats.L9_2.Defs
namespace Cats.L9_2.Exercises
open Cats Cats.L2_1 Cats.L9_2

universe u v u₁ v₁ u₂ v₂ u₃ v₃

variable {C : Type u₁} [Category.{u₁, v₁} C] {D : Type u₂} [Category.{u₂, v₂} D]
  {E : Type u₃} [Category.{u₃, v₃} E]

/-! ### Vertical composition -/

-- #region vertical_cut
theorem first_toList (A : Type) : (first.vcomp toList).app A = id := by
  sorry

theorem toList_first (A : Type) (x : A) (xs : List A) :
    (toList.vcomp first).app A (x :: xs) = [x] := by
  sorry
-- #endregion

-- #region nat_iso
/-- `IsIso (Obj := …) α` is the definition of Lecture 2.1, used in the functor category. -/
theorem isIso_iff_components {F G : Functor C D} (α : NatTrans F G) :
    IsIso (Obj := Functor C D) α ↔ ∀ A, IsIso (α.app A) := by
  sorry
-- #endregion

/-! ### Horizontal composition -/

-- #region hcomp_natural
/-- The exercise for the dedicated reader. -/
theorem hcomp_natural {G G' : Functor D E} {F F' : Functor C D} (β : NatTrans G G')
    (α : NatTrans F F') {A B : C} (f : A ⟶ B) :
    G'.map (F'.map f) ⊚ (β.app (F'.obj A) ⊚ G.map (α.app A))
      = (β.app (F'.obj B) ⊚ G.map (α.app B)) ⊚ G.map (F.map f) := by
  sorry
-- #endregion

-- #region whiskers
theorem inside_first {G G' : Functor D E} {F F' : Functor C D} (β : NatTrans G G')
    (α : NatTrans F F') : (whiskerR β F').vcomp (whiskerL G α) = hcomp β α := by
  sorry

theorem outside_first {G G' : Functor D E} {F F' : Functor C D} (β : NatTrans G G')
    (α : NatTrans F F') : (whiskerL G' α).vcomp (whiskerR β F) = hcomp β α := by
  sorry

theorem whisker_is_hcomp (G : Functor D E) {F F' : Functor C D} (α : NatTrans F F') :
    hcomp (NatTrans.id G) α = whiskerL G α := by
  sorry
-- #endregion

/-! ### Interchange -/

-- #region interchange
theorem interchange {F F' F'' : Functor C D} {G G' G'' : Functor D E}
    (α : NatTrans F F') (α' : NatTrans F' F'') (β : NatTrans G G') (β' : NatTrans G' G'') :
    hcomp (β'.vcomp β) (α'.vcomp α) = (hcomp β' α').vcomp (hcomp β α) := by
  apply NatTrans.ext
  intro A
  show (β'.app (F''.obj A) ⊚ β.app (F''.obj A)) ⊚ G.map (α'.app A ⊚ α.app A)
    = (β'.app (F''.obj A) ⊚ G'.map (α'.app A)) ⊚ (β.app (F'.obj A) ⊚ G.map (α.app A))
  sorry
-- #endregion

-- #region hcomp_id
theorem hcomp_id (G : Functor D E) (F : Functor C D) :
    hcomp (NatTrans.id G) (NatTrans.id F) = NatTrans.id (G.comp F) := by
  sorry
-- #endregion

-- #region eckmann_hilton
theorem eckmann_hilton {M : Type} (dot star : M → M → M) (e : M)
    (dot_l : ∀ a, dot e a = a) (dot_r : ∀ a, dot a e = a)
    (star_l : ∀ a, star e a = a) (star_r : ∀ a, star a e = a)
    (interchange : ∀ a b c d, star (dot a b) (dot c d) = dot (star a c) (star b d)) (a b : M) :
    star a b = dot a b ∧ dot a b = dot b a := by
  sorry
-- #endregion

/-! ### Cat has exponentials -/

-- #region curry
/-- Fix the first argument of a functor of two arguments. The two laws are for you. -/
def fixFirst (P : Functor (C × D) E) (A : C) : Functor D E where
  obj X := P.obj (A, X)
  map g := P.map (A := (A, _)) (B := (A, _)) (𝟙 A, g)
  map_id X := by
    sorry
  map_comp g f := by
    sorry
-- #endregion

/-! ### Relations and timetables -/

-- #region rel_assoc
theorem relComp_assoc {A B C D : Type} (T : C → D → Prop) (S : B → C → Prop) (R : A → B → Prop) :
    relComp (relComp T S) R = relComp T (relComp S R) := by
  sorry
-- #endregion

-- #region table_unit
/-- Changing trains zero times: the identity timetable is neutral up to isomorphism. -/
theorem table_unit {A B : Type} (R : Table A B) (a : A) (b : B) :
    ∃ (to : ((Table.one B).comp R) a b → R a b) (back : R a b → ((Table.one B).comp R) a b),
      (∀ x, back (to x) = x) ∧ (∀ r, to (back r) = r) := by
  sorry
-- #endregion

/-! ### Groupoids -/

-- #region points
theorem points_groupoid (A : Type u) : IsGroupoid (Points A) := by
  sorry

theorem only_loop {A : Type u} (a : A) (p : a = a) : p = rfl := by
  sorry
-- #endregion

end Cats.L9_2.Exercises
