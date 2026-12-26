/-
Lecture III 4.1: solutions. Try the exercises first.
-/
import Cats.III.L4_1.Defs
namespace Cats.III.L4_1.Solutions
open Cats Cats.III.L4_1
open Cats.I.L9_2 (listF optionF first)
open Cats.I.L10_1 (MonadOn listMonad listJoin)
open Cats.II.L9_2 (IsAlgebra listM)

universe u₁ v₁ u₂ v₂ u₃ v₃ u₄ v₄

section whiskers
variable {B : Type u₄} [Category.{u₄, v₄} B] {C : Type u₁} [Category.{u₁, v₁} C]
  {D : Type u₂} [Category.{u₂, v₂} D] {E : Type u₃} [Category.{u₃, v₃} E]

-- #region both_sides
/-- Lift first or shift first: the same component, `H (α at F b)`. -/
theorem both_sides (H : Functor D E) {G G' : Functor C D} (α : NatTrans G G') (F : Functor B C) (b : B) :
    (whiskerRight (whiskerLeft H α) F).app b = H.map (α.app (F.obj b)) ∧
    (whiskerLeft H (whiskerRight α F)).app b = H.map (α.app (F.obj b)) := ⟨rfl, rfl⟩
-- #endregion

-- #region square_from_slide
/-- The naturality square of `α`, read off from two dots that slide past each other. -/
theorem square_from_slide {G G' : Functor C D} (α : NatTrans G G') {a b : C} (f : a ⟶ b) :
    G'.map f ⊚ α.app a = α.app b ⊚ G.map f :=
  (congrArg (fun β => β.app .star) (slide α (dot f))).symm
-- #endregion

end whiskers

-- #region other_family
/-- The first entry of every row, and then the list in reverse order. -/
def backwards : NatTrans (listF.comp listF) (listF.comp optionF) where
  app _ := fun xss => (xss.map List.head?).reverse
  naturality f := by
    funext (xss : List (List _))
    show (xss.map List.head?).reverse.map (Option.map f)
       = ((xss.map (List.map f)).map List.head?).reverse
    rw [List.map_reverse]
    congr 1
    induction xss with
    | nil => rfl
    | cons xs xss ih => cases xs <;> exact congrArg (_ :: ·) ih

theorem backwards_is_no_lift : backwards ≠ whiskerLeft listF first := fun h =>
  have e : ([some 2, some 1] : List (Option Nat)) = [some 1, some 2] :=
    congrFun (congrArg (fun α => α.app Nat) h) [[1], [2]]
  absurd e (by decide)
-- #endregion

section monads
variable {C : Type u₁} [Category.{u₁, v₁} C] {T : Functor C C}

-- #region shift_is_lift
/-- If wrapping the whole is wrapping inside, then flattening can be undone. -/
theorem shift_is_lift (m : MonadOn T)
    (h : ∀ a, (m.η.app (T.obj a) : T.obj a ⟶ T.obj (T.obj a)) = T.map (m.η.app a)) (a : C) :
    (m.η.app (T.obj a) : T.obj a ⟶ T.obj (T.obj a)) ⊚ m.μ.app a = 𝟙 (T.obj (T.obj a)) :=
  let wrap  : T.obj a ⟶ T.obj (T.obj a) := m.η.app (T.obj a)               -- `η` at `T a`
  let wrap' : T.obj (T.obj a) ⟶ T.obj (T.obj (T.obj a)) := m.η.app (T.obj (T.obj a))
  let flat  : T.obj (T.obj a) ⟶ T.obj a := m.μ.app a
  have slid : wrap ⊚ flat = T.map flat ⊚ wrap' := (m.η.naturality flat).symm
  calc wrap ⊚ flat
    _ = T.map flat ⊚ wrap'       := slid
    _ = T.map flat ⊚ T.map wrap  := congrArg (fun k => T.map flat ⊚ k) (h (T.obj a))
    _ = T.map (flat ⊚ wrap)      := (T.map_comp _ _).symm
    _ = T.map (𝟙 (T.obj a))      := congrArg (fun k => T.map k) (m.left_unit a)
    _ = 𝟙 (T.obj (T.obj a))      := T.map_id _
-- #endregion

-- #region wrong_wrap
/-- `T σ` after `η` at `T a` is not the identity: it is `η` after `σ`. -/
theorem wrong_wrap (m : MonadOn T) (A : Algebra T) :
    T.map A.act ⊚ (m.η.app (T.obj A.carrier) : T.obj A.carrier ⟶ T.obj (T.obj A.carrier))
      = m.η.app A.carrier ⊚ A.act :=
  m.η.naturality A.act
-- #endregion

-- #region all_at_once
/-- A natural family `T ⇒ Id` is an algebra on every object, and every arrow respects them. -/
def allAtOnce (e : NatTrans T (Functor.id C)) : Functor C (Algebra T) where
  obj a := ⟨a, e.app a⟩
  map f := ⟨f, e.naturality f⟩
  map_id _ := rfl
  map_comp _ _ := rfl
-- #endregion

-- #region family_of_algebras
/-- `σ : T A ⇒ A` for a *functor* `A`, with both laws. Then every `A x` carries an algebra of the monad … -/
theorem each_is_algebra {X : Type u₂} [Category.{u₂, v₂} X] (m : MonadOn T) (A : Functor X C)
    (σ : NatTrans (T.comp A) A)
    (unit : σ.vcomp (whiskerRight m.η A) = NatTrans.id A)
    (mult : σ.vcomp (whiskerRight m.μ A) = σ.vcomp (whiskerLeft T σ)) (x : X) :
    IsAlgebra m ⟨A.obj x, σ.app x⟩ where
  unit := congrArg (fun α => α.app x) unit
  mult := congrArg (fun α => α.app x) mult

/-- … and every `A f` is an arrow of algebras. -/
def each_is_arrow {X : Type u₂} [Category.{u₂, v₂} X] (A : Functor X C)
    (σ : NatTrans (T.comp A) A) {x y : X} (f : x ⟶ y) :
    (⟨A.obj x, σ.app x⟩ : Algebra T) ⟶ ⟨A.obj y, σ.app y⟩ where
  arrow := A.map f
  comm  := σ.naturality f
-- #endregion

end monads

-- #region constant
/-- "Always `c`" obeys the second law, whatever the monad is. -/
theorem constant_mult {T : Functor Type Type} (m : MonadOn T) {A : Type} (c : A) :
    let σ : T.obj A → A := fun _ => c
    (fun x => σ (m.μ.app A x)) = (fun x => σ (T.map σ x)) := rfl

/-- It obeys the first law only if there is no other value than `c`. -/
theorem constant_unit {T : Functor Type Type} (m : MonadOn T) {A : Type} (c : A)
    (h : IsAlgebra m ⟨A, fun _ => c⟩) (x : A) : x = c := (congrFun h.unit x).symm
-- #endregion

-- #region press_twice
/-- For every fair evaluator of the lamp monad, on any type: two presses cancel. -/
theorem press_twice {A : Type} (σ : A × Bool → A) (h : IsAlgebra pressM ⟨A, σ⟩) (x : A) :
    σ (σ (x, true), true) = x :=
  calc σ (σ (x, true), true)
    _ = σ (x, false) := (congrFun h.mult ((x, true), true)).symm   -- flattened: `xor true true`
    _ = x            := congrFun h.unit x
-- #endregion

end Cats.III.L4_1.Solutions
