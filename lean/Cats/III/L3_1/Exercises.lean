/-
Lecture III 3.1: EXERCISES. Replace each `sorry` with a proof or a definition.

Open the `lean/` folder in an editor with Lean support, or run `lake build` in it.
A finished exercise makes the "declaration uses `sorry`" warning disappear.

From `Defs.lean` and the shared files:
  `β.vcomp α`          the dot β above the dot α
  `whiskerLeft G α`    `G ⋆ α`: the dot α, with the bare string G on its left
  `whiskerRight β F`   `β ⋆ F`: the dot β, with the bare string F on its right
  `slide β α`          the two heights of β and α give the same
  `adj.unit`, `adj.counit`   the cup `Id ⟹ R L` and the cap `L R ⟹ Id`
  `snake_L adj`, `snake_R adj`   the two snakes
  `bend adj f`, `unbend adj g`   bend an input `L` to an output `R`, and back

Tactics and facts that are enough for this file:
  `NatTrans.ext fun a => …`   two natural transformations are equal if all components are
  `rw [← h]`                  use the equation `h` from right to left
  `h.symm`, `h.trans k`       turn an equation round, chain two equations
  `congrArg f h`              from `h : x = y` get `f x = f y`
-/
import Cats.III.L3_1.Defs
namespace Cats.III.L3_1.Exercises
open Cats Cats.III.L3_1
open Cats.II.L5_2 (NatLe costF rollsF eta eps)
open Cats.II.L6_1 (times power curryAdjunction)
open Cats.II.L6_2 (F freeForget monadOf)

universe u₁ v₁ u₂ v₂ u₃ v₃

variable {B : Type u₃} [Category.{u₃, v₃} B] {C : Type u₁} [Category.{u₁, v₁} C]
  {D : Type u₂} [Category.{u₂, v₂} D]

-- #region natural_of_slides
/-- If a family slides past every single arrow, drawn as a dot, then it is natural. -/
theorem natural_of_slides {E : Type u₂} [Category.{u₂, v₂} E] {G G' : Functor D E} (β : Family G G')
    (h : ∀ {x y : D} (k : x ⟶ y), SlidesPast β (dot k)) {x y : D} (k : x ⟶ y) :
    G'.map k ⊚ β x = β y ⊚ G.map k :=
  sorry
-- #endregion

-- #region wrong_cup
/-- In the shop there is no cup with `L` on the left and `R` on the right. -/
theorem no_wrong_cup (α : NatTrans (Functor.id NatLe) (costF.comp rollsF)) : False :=
  sorry
-- #endregion

-- #region one_cup
/-- One cap, two cups: if one cup makes the snake of `R` straight and the other one the snake of `L`,
then the two cups are equal. -/
theorem one_cup {L : Functor C D} {R : Functor D C} (cap : NatTrans (L.comp R) (Functor.id D))
    (cup cup' : NatTrans (Functor.id C) (R.comp L))
    (sR : (whiskerLeft R cap).vcomp (whiskerRight cup R) = NatTrans.id R)
    (sL : (whiskerRight cap L).vcomp (whiskerLeft L cup') = NatTrans.id L) : cup = cup' :=
  NatTrans.ext fun c =>
    let e : L.obj (R.obj (L.obj c)) ⟶ L.obj c := cap.app (L.obj c)
    let n : c ⟶ R.obj (L.obj c) := cup.app c
    let n' : c ⟶ R.obj (L.obj c) := cup'.app c
    let far : R.obj (L.obj c) ⟶ R.obj (L.obj (R.obj (L.obj c))) := cup.app (R.obj (L.obj c))
    sorry
-- #endregion

-- #region bend_unbend
/-- Bend back first, and then bend. -/
theorem bend_unbend {L : Functor C D} {R : Functor D C} (adj : Adjunction L R)
    {A : Functor B C} {K : Functor B D} (g : NatTrans A (R.comp K)) : bend adj (unbend adj g) = g :=
  sorry
-- #endregion

-- #region bend_natural
/-- A dot `k` on the input that is not bent may be put on before or after the bending. -/
theorem bend_before {L : Functor C D} {R : Functor D C} (adj : Adjunction L R)
    {A A' : Functor B C} {K : Functor B D} (f : NatTrans (L.comp A) K) (k : NatTrans A' A) :
    bend adj (f.vcomp (whiskerLeft L k)) = (bend adj f).vcomp k :=
  sorry
-- #endregion

-- #region bend_left
/-- The other side: `R` stands on the right of the inputs, and becomes an output `L`. -/
def bendR {E : Type u₃} [Category.{u₃, v₃} E] {L : Functor C D} {R : Functor D C} (adj : Adjunction L R)
    {H : Functor C E} {K : Functor D E} (g : NatTrans (H.comp R) K) : NatTrans H (K.comp L) :=
  sorry
-- #endregion

-- #region unbend_left
/-- And back. -/
def unbendR {E : Type u₃} [Category.{u₃, v₃} E] {L : Functor C D} {R : Functor D C} (adj : Adjunction L R)
    {H : Functor C E} {K : Functor D E} (h : NatTrans H (K.comp L)) : NatTrans (H.comp R) K :=
  sorry
-- #endregion

-- #region mate
/-- A dot from `L` to `L'` turns round and becomes a dot from `R'` to `R`. -/
def mate {L L' : Functor C D} {R R' : Functor D C} (adj : Adjunction L R) (adj' : Adjunction L' R')
    (σ : NatTrans L L') : NatTrans R' R :=
  sorry
-- #endregion

-- #region bind_bend
/-- `bind f`, "apply `f` inside, then flatten", is `R` of the arrow that you get by bending `f` back. -/
theorem bind_is_unbent {L : Functor C D} {R : Functor D C} (adj : Adjunction L R) {a b : C}
    (f : a ⟶ R.obj (L.obj b)) :
    R.map (eps adj (L.obj b) ⊚ L.map f) = R.map (eps adj (L.obj b)) ⊚ R.map (L.map f) :=
  sorry
-- #endregion

end Cats.III.L3_1.Exercises
