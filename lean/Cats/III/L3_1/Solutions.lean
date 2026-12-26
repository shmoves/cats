/-
Lecture III 3.1: solutions.
-/
import Cats.III.L3_1.Defs
namespace Cats.III.L3_1.Solutions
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
  (h k ()).symm
-- #endregion

-- #region wrong_cup
/-- In the shop there is no cup with `L` on the left and `R` on the right. -/
theorem no_wrong_cup (α : NatTrans (Functor.id NatLe) (costF.comp rollsF)) : False :=
  absurd (α.app ⟨7⟩).down (by decide)            -- 7 ≤ cost (rolls 7) = 6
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
    have pullR : R.map e ⊚ far = 𝟙 (R.obj (L.obj c)) := congrArg (fun α => α.app (L.obj c)) sR
    have pullL : e ⊚ L.map n' = 𝟙 (L.obj c) := congrArg (fun α => α.app c) sL
    have slid : R.map (L.map n') ⊚ n = far ⊚ n' := cup.naturality n'
    calc n
      _ = R.map (e ⊚ L.map n') ⊚ n            := by rw [pullL, R.map_id, Category.id_comp]
      _ = R.map e ⊚ (R.map (L.map n') ⊚ n)    := by rw [R.map_comp, Category.assoc]
      _ = R.map e ⊚ (far ⊚ n')                := by rw [slid]
      _ = n'                                  := by rw [← Category.assoc, pullR, Category.id_comp]
-- #endregion

-- #region bend_unbend
/-- Bend back first, and then bend. -/
theorem bend_unbend {L : Functor C D} {R : Functor D C} (adj : Adjunction L R)
    {A : Functor B C} {K : Functor B D} (g : NatTrans A (R.comp K)) : bend adj (unbend adj g) = g :=
  let cap : NatTrans (R.comp (L.comp (R.comp K))) (R.comp K) := whiskerLeft R (whiskerRight adj.counit K)
  let cupBelow : NatTrans A (R.comp (L.comp A)) := whiskerRight adj.unit A
  let cupAbove : NatTrans (R.comp K) (R.comp (L.comp (R.comp K))) := whiskerRight adj.unit (R.comp K)
  have slid : (whiskerLeft R (whiskerLeft L g)).vcomp cupBelow = cupAbove.vcomp g := (slide adj.unit g).symm
  have pulled : cap.vcomp cupAbove = NatTrans.id (R.comp K) :=
    congrArg (fun α => whiskerRight α K) (snake_R adj)
  calc bend adj (unbend adj g)
    _ = cap.vcomp ((whiskerLeft R (whiskerLeft L g)).vcomp cupBelow) :=
          NatTrans.ext fun b =>
            (congrArg (fun k => k ⊚ eta adj (A.obj b)) (R.map_comp _ _)).trans (Category.assoc _ _ _)
    _ = cap.vcomp (cupAbove.vcomp g)     := by rw [slid]                              -- slide
    _ = (cap.vcomp cupAbove).vcomp g     := NatTrans.ext fun _ => (Category.assoc _ _ _).symm
    _ = (NatTrans.id (R.comp K)).vcomp g := by rw [pulled]                            -- pull
    _ = g                                := NatTrans.ext fun _ => Category.id_comp _
-- #endregion

-- #region bend_natural
/-- A dot `k` on the input that is not bent may be put on before or after the bending. -/
theorem bend_before {L : Functor C D} {R : Functor D C} (adj : Adjunction L R)
    {A A' : Functor B C} {K : Functor B D} (f : NatTrans (L.comp A) K) (k : NatTrans A' A) :
    bend adj (f.vcomp (whiskerLeft L k)) = (bend adj f).vcomp k :=
  NatTrans.ext fun b =>
    let n (c : C) : c ⟶ R.obj (L.obj c) := adj.unit.app c
    have slid : R.map (L.map (k.app b)) ⊚ n (A'.obj b) = n (A.obj b) ⊚ k.app b := adj.unit.naturality (k.app b)
    calc R.map (f.app b ⊚ L.map (k.app b)) ⊚ n (A'.obj b)
      _ = R.map (f.app b) ⊚ (R.map (L.map (k.app b)) ⊚ n (A'.obj b)) :=
            (congrArg (fun j => j ⊚ n (A'.obj b)) (R.map_comp _ _)).trans (Category.assoc _ _ _)
      _ = R.map (f.app b) ⊚ (n (A.obj b) ⊚ k.app b) := congrArg (fun j => R.map (f.app b) ⊚ j) slid
      _ = (R.map (f.app b) ⊚ n (A.obj b)) ⊚ k.app b := (Category.assoc _ _ _).symm
-- #endregion

-- #region bend_left
/-- The other side: `R` stands on the right of the inputs, and becomes an output `L`. -/
def bendR {E : Type u₃} [Category.{u₃, v₃} E] {L : Functor C D} {R : Functor D C} (adj : Adjunction L R)
    {H : Functor C E} {K : Functor D E} (g : NatTrans (H.comp R) K) : NatTrans H (K.comp L) :=
  (whiskerRight g L).vcomp (whiskerLeft H adj.unit)
-- #endregion

-- #region unbend_left
/-- And back. -/
def unbendR {E : Type u₃} [Category.{u₃, v₃} E] {L : Functor C D} {R : Functor D C} (adj : Adjunction L R)
    {H : Functor C E} {K : Functor D E} (h : NatTrans H (K.comp L)) : NatTrans (H.comp R) K :=
  (whiskerLeft K adj.counit).vcomp (whiskerRight h R)
-- #endregion

-- #region mate
/-- A dot from `L` to `L'` turns round and becomes a dot from `R'` to `R`. -/
def mate {L L' : Functor C D} {R R' : Functor D C} (adj : Adjunction L R) (adj' : Adjunction L' R')
    (σ : NatTrans L L') : NatTrans R' R :=
  (whiskerLeft R adj'.counit).vcomp
    ((whiskerLeft R (whiskerRight σ R')).vcomp (whiskerRight adj.unit R'))

/-- A renaming of states, from `Bool` to `Nat`. On pairs it goes forwards, on functions backwards. -/
def rename : NatTrans (times Bool) (times Nat) where
  app _ := fun (a, s) => (a, if s then 1 else 0)
  naturality _ := rfl
example : ((mate (curryAdjunction Bool) (curryAdjunction Nat) rename).app Nat : (Nat → Nat) → (Bool → Nat))
    (fun n => 10 * n + 7) true = 17 := rfl
-- #endregion

-- #region bind_bend
/-- `bind f`, "apply `f` inside, then flatten", is `R` of the arrow that you get by bending `f` back. -/
theorem bind_is_unbent {L : Functor C D} {R : Functor D C} (adj : Adjunction L R) {a b : C}
    (f : a ⟶ R.obj (L.obj b)) :
    R.map (eps adj (L.obj b) ⊚ L.map f) = R.map (eps adj (L.obj b)) ⊚ R.map (L.map f) :=
  R.map_comp _ _

example (f : Nat → List Nat) (xs : List Nat) :
    (monadOf freeForget).μ.app Nat (xs.map f) = xs.flatMap f :=
  congrFun (Cats.II.L6_2.list_join Nat) (xs.map f) |>.trans (by
    induction xs with
    | nil => rfl
    | cons x xs ih => exact congrArg (f x ++ ·) ih)
-- #endregion

end Cats.III.L3_1.Solutions
