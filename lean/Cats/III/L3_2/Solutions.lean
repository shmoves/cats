/-
Lecture III 3.2: SOLUTIONS.
-/
import Cats.III.L3_2.Defs
namespace Cats.III.L3_2.Solutions
open Cats Cats.III.L3_2
open Cats.I.L10_1 (MonadOn listMonad listJoin listJoin_append)
open Cats.I.L4_1 (Partial)
open Cats.II.L5_2 (Pointed addDefault dropDefault optionAdj eta eps eps_natural triangle_L triangle_R)
open Cats.II.L6_2 (monadOf)
open Cats.II.L9_2 (IsAlgebra listM)

universe u₁ v₁ u₂ v₂

/-! ### Strips -/

section
variable {C : Type u₁} [Category.{u₁, v₁} C] {D : Type u₂} [Category.{u₂, v₂} D]
  {L : Functor C D} {R : Functor D C}

-- #region coassoc
/-- Two dots `η` side by side, in the region `C`. This is the heart of the comonad `L R`. -/
theorem units_slide (adj : Adjunction L R) (a : C) :
    (adj.unit.app (R.obj (L.obj a)) : R.obj (L.obj a) ⟶ R.obj (L.obj (R.obj (L.obj a)))) ⊚ adj.unit.app a
      = R.map (L.map (adj.unit.app a)) ⊚ adj.unit.app a :=
  (adj.unit.naturality (adj.unit.app a)).symm         -- the arrow in the square is itself an `η`
-- #endregion

/-! ### Adjunctions for one monad -/

-- #region upstairs_algebra
/-- Every object upstairs leaves an algebra of the monad downstairs. -/
theorem upstairs_algebra (adj : Adjunction L R) (d : D) :
    IsAlgebra (monadOf adj) ⟨R.obj d, R.map (eps adj d)⟩ where
  unit := triangle_R adj d                                  -- the snake of `R`
  mult :=                                                   -- `ε` is natural, at an arrow that is itself `ε`
    calc R.map (eps adj d) ⊚ R.map (eps adj (L.obj (R.obj d)))
      _ = R.map (eps adj d ⊚ eps adj (L.obj (R.obj d)))       := (R.map_comp _ _).symm
      _ = R.map (eps adj d ⊚ L.map (R.map (eps adj d)))       := by rw [eps_natural adj (eps adj d)]
      _ = R.map (eps adj d) ⊚ R.map (L.map (R.map (eps adj d))) := R.map_comp _ _
-- #endregion
end

-- #region into_pointed
/-- From partial functions to pointed types: `none` becomes a value like any other. -/
def intoPointed : Functor Partial Pointed where
  obj A := ⟨Option A.type, none⟩
  map f := ⟨fun o => o.bind f, rfl⟩
  map_id _ := Pointed.Hom.ext fun o => by cases o <;> rfl
  map_comp _ _ := Pointed.Hom.ext fun o => by cases o <;> rfl

/-- It is an arrow between the two adjunctions: it commutes with both left and both right adjoints. -/
example : intoPointed.comp always = addDefault := by
  show Functor.mk _ _ _ _ = Functor.mk _ _ _ _
  congr; funext A B f
  exact Pointed.Hom.ext fun o => by cases o <;> rfl
example : dropDefault.comp intoPointed = andThen := rfl
-- #endregion

/-! ### Fair evaluators -/

-- #region option_fits
/-- For `Option`, the second law follows from the first. -/
theorem option_fits {A : Type} (σ : Option A → A) :
    IsAlgebra (monadOf optionAdj) ⟨A, σ⟩ ↔ ∀ a, σ (some a) = a := by
  constructor
  · exact fun h a => congrFun h.unit a
  · intro one
    refine ⟨funext one, funext fun oo => ?_⟩
    cases oo with
    | none => rfl                                     -- both ways: σ none
    | some o =>
      cases o with
      | none => exact (one (σ none)).symm             -- flatten: σ none. inside first: σ (some (σ none))
      | some a => exact congrArg σ (congrArg some (one a).symm)
-- #endregion

-- #region empty_invisible
/-- In a fair evaluator, the value of the empty list may be inserted anywhere. -/
theorem empty_invisible {A : Type} (σ : List A → A) (h : IsAlgebra listM ⟨A, σ⟩) (xs ys : List A) :
    σ (xs ++ σ [] :: ys) = σ (xs ++ ys) := by
  obtain ⟨one, flat⟩ := (fits_iff σ).mp h
  have wrap : ∀ zs : List A, (zs.map fun z => [z]).map σ = zs := by
    intro zs
    induction zs with
    | nil => rfl
    | cons z zs ih =>
      show σ [z] :: (zs.map fun z => [z]).map σ = z :: zs
      rw [one, ih]
  have join : ∀ zs : List A, listJoin (zs.map fun z => [z]) = zs := by
    intro zs
    induction zs with
    | nil => rfl
    | cons z zs ih => exact congrArg (z :: ·) ih
  let xss := (xs.map fun z => [z]) ++ [] :: (ys.map fun z => [z])      -- the empty list in the middle
  calc σ (xs ++ σ [] :: ys)
    _ = σ (xss.map σ)      := by
          show _ = σ (List.map σ ((xs.map fun z => [z]) ++ [] :: (ys.map fun z => [z])))
          rw [List.map_append, List.map_cons, wrap, wrap]
    _ = σ (listJoin xss)   := (flat xss).symm
    _ = σ (xs ++ ys)       := by
          show σ (listJoin ((xs.map fun z => [z]) ++ [] :: (ys.map fun z => [z]))) = _
          rw [listJoin_append]
          show σ (listJoin (xs.map fun z => [z]) ++ listJoin (ys.map fun z => [z])) = _
          rw [join, join]
-- #endregion

-- #region first_nonzero_fits
theorem firstNonzero_fits : IsAlgebra listM ⟨Nat, firstNonzero⟩ := by
  refine (fits_iff _).mpr ⟨fun x => ?_, mult_of_append firstNonzero
    (fun x r => if x = 0 then r else x) (fun _ _ => rfl) fun xs ys => ?_⟩
  · show (if x = 0 then 0 else x) = x                         -- if x is 0, the answer 0 is right
    by_cases h : x = 0
    · rw [ite_eq_left h, h]
    · rw [ite_eq_right h]
  · induction xs with
    | nil => rfl
    | cons x xs ih =>
      show (if x = 0 then firstNonzero (xs ++ ys) else x)
         = if (if x = 0 then firstNonzero xs else x) = 0 then firstNonzero ys
           else (if x = 0 then firstNonzero xs else x)
      by_cases h : x = 0
      · simp only [ite_eq_left h, ih]
      · simp only [ite_eq_right h]
-- #endregion

section
variable {C : Type u₁} [Category.{u₁, v₁} C] {T : Functor C C}

-- #region unit_from_mult
/-- If `σ` obeys the second law, and can be cancelled on the right, it obeys the first. -/
theorem unit_from_mult (m : MonadOn T) {a : C} (σ : T.obj a ⟶ a)
    (mult : σ ⊚ m.join a = σ ⊚ T.map σ)
    (epi : ∀ {x : C} (g h : a ⟶ x), g ⊚ σ = h ⊚ σ → g = h) :
    σ ⊚ m.ret a = 𝟙 a :=
  epi _ _ <|
    calc (σ ⊚ m.ret a) ⊚ σ
      _ = σ ⊚ (m.ret a ⊚ σ)                    := Category.assoc _ _ _
      _ = σ ⊚ (T.map σ ⊚ m.ret (T.obj a))      := by rw [m.ret_nat]
      _ = (σ ⊚ T.map σ) ⊚ m.ret (T.obj a)      := (Category.assoc _ _ _).symm
      _ = (σ ⊚ m.join a) ⊚ m.ret (T.obj a)     := by rw [mult]
      _ = σ ⊚ (m.join a ⊚ m.ret (T.obj a))     := Category.assoc _ _ _
      _ = σ                                    := by rw [m.join_ret, Category.comp_id]
      _ = 𝟙 a ⊚ σ                              := (Category.id_comp σ).symm
-- #endregion
end

end Cats.III.L3_2.Solutions
