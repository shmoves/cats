/-
Lecture III 3.2: Monad algebras. Definitions used by the chapter and the exercises.
Whiskering and sliding are in `Cats/Horizontal.lean`, `Algebra` is in `Cats/Algebra.lean`,
`IsAlgebra` (the two laws) is in `Cats/II/L9_2`, `monadOf` is in `Cats/II/L6_2`,
pointed types and `optionAdj` are in `Cats/II/L5_2`, partial functions are in `Cats/I/L4_1`.
-/
import Cats.Horizontal
import Cats.MonadAlgebra
import Cats.II.L6_2.Defs
import Cats.I.L4_1.Defs
namespace Cats.III.L3_2
open Cats
open Cats.I.L10_1 (MonadOn listMonad listJoin listJoin_append optJoin)
open Cats.I.L4_1 (Partial)
open Cats.II.L5_2 (Pointed addDefault dropDefault optionAdj eta eps eps_natural triangle_L triangle_R)
open Cats.II.L6_2 (monadOf)
open Cats.II.L9_2 (IsAlgebra listM)

universe u₁ v₁ u₂ v₂

/-! ## The monad laws of a strip, as equations between pictures -/

section strips
variable {C : Type u₁} [Category.{u₁, v₁} C] {D : Type u₂} [Category.{u₂, v₂} D]

-- #region under
/-- What happens between two strings may be done under them: `G ⋆ (β · α) = (G ⋆ β) · (G ⋆ α)`. -/
theorem left_vcomp {X Y Z : Functor C D} (G : Functor D C) (β : NatTrans Y Z) (α : NatTrans X Y) :
    whiskerLeft G (β.vcomp α) = (whiskerLeft G β).vcomp (whiskerLeft G α) :=
  NatTrans.ext fun _ => G.map_comp _ _
-- #endregion

variable {L : Functor C D} {R : Functor D C} (adj : Adjunction L R)

-- #region strip
/-- One string `T` is the strip `R L`. Its multiplication is `R ⋆ ε ⋆ L`. -/
def mult : NatTrans ((R.comp L).comp (R.comp L)) (R.comp L) :=
  whiskerLeft R (whiskerRight adj.counit L)

example (a : C) : (mult adj).app a = (monadOf adj).μ.app a := rfl     -- the μ of II 6.2
-- #endregion

-- #region snakes
/-- The two snakes, as equations between natural transformations. -/
theorem snake_L :
    (whiskerRight adj.counit L).vcomp (whiskerLeft L adj.unit) = NatTrans.id L :=
  NatTrans.ext adj.triangle_left
theorem snake_R :
    (whiskerLeft R adj.counit).vcomp (whiskerRight adj.unit R) = NatTrans.id R :=
  NatTrans.ext adj.triangle_right
-- #endregion

-- #region unit-inside
/-- `μ · (T ⋆ η) = id`: the snake of `L`, with a string `R` standing on its left. -/
theorem unit_inside :
    (mult adj).vcomp (whiskerLeft (R.comp L) adj.unit) = NatTrans.id (R.comp L) :=
  have step₁ : (mult adj).vcomp (whiskerLeft (R.comp L) adj.unit)
      = whiskerLeft R ((whiskerRight adj.counit L).vcomp (whiskerLeft L adj.unit)) :=
    (left_vcomp R (whiskerRight adj.counit L) (whiskerLeft L adj.unit)).symm
  have step₂ : whiskerLeft R ((whiskerRight adj.counit L).vcomp (whiskerLeft L adj.unit))
      = whiskerLeft R (NatTrans.id L) := congrArg (fun α => whiskerLeft R α) (snake_L adj)
  have step₃ : whiskerLeft R (NatTrans.id L) = NatTrans.id (R.comp L) :=
    NatTrans.ext fun _ => R.map_id _
  step₁.trans (step₂.trans step₃)
-- #endregion

-- #region unit-outside
/-- `μ · (η ⋆ T) = id`: the snake of `R`, with a string `L` standing on its right. -/
theorem unit_outside :
    (mult adj).vcomp (whiskerRight adj.unit (R.comp L)) = NatTrans.id (R.comp L) :=
  congrArg (fun α => whiskerRight α L) (snake_R adj)
-- #endregion

-- #region assoc
/-- `μ · (μ ⋆ T) = μ · (T ⋆ μ)`: two dots `ε` side by side, and one slides past the other. -/
theorem assoc :
    (mult adj).vcomp (whiskerRight (mult adj) (R.comp L))
      = (mult adj).vcomp (whiskerLeft (R.comp L) (mult adj)) :=
  NatTrans.ext fun a =>
    let e  := eps adj (L.obj a)                                -- ε at `L a`
    let e' := eps adj (L.obj (R.obj (L.obj a)))                -- ε at `L R L a`
    have slid : e ⊚ e' = e ⊚ L.map (R.map e) :=                -- the only step that says something
      (congrArg (fun α => α.app (L.obj a)) (slide adj.counit adj.counit)).symm
    calc R.map e ⊚ R.map e'
      _ = R.map (e ⊚ e')                    := (R.map_comp _ _).symm
      _ = R.map (e ⊚ L.map (R.map e))       := congrArg (fun k => R.map k) slid
      _ = R.map e ⊚ R.map (L.map (R.map e)) := R.map_comp _ _
-- #endregion
end strips

/-! ## Two adjunctions for the monad `Option` -/

-- #region partial-adjunction
/-- Types into partial functions: a function that always answers. -/
def always : Functor Type Partial where
  obj A := ⟨A⟩
  map f := fun a => some (f a)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Back again: a partial function from `A` to `B` becomes a function on `Option`. -/
def andThen : Functor Partial Type where
  obj A := Option A.type
  map f := fun o => o.bind f
  map_id _ := funext fun o => by cases o <;> rfl
  map_comp _ _ := funext fun o => by cases o <;> rfl

def partialAdj : Adjunction always andThen where
  unit   := { app := fun _ a => some a, naturality := fun _ => rfl }
  counit := { app := fun _ o => o       -- the partial function `Option A ⇀ A` that opens the option
              naturality := fun _ => funext fun o => by cases o <;> rfl }
  triangle_left _ := rfl
  triangle_right _ := funext fun o => by cases o <;> rfl
-- #endregion

-- #region same-monad
/-- Both adjunctions give the same functor, the same unit and the same multiplication. -/
example : andThen.comp always = dropDefault.comp addDefault := by
  show Functor.mk _ _ _ _ = Functor.mk _ _ _ _
  congr; funext A B f o; cases o <;> rfl
example (A : Type) : (monadOf partialAdj).η.app A = (monadOf optionAdj).η.app A := rfl
theorem same_mult (A : Type) :
    (monadOf partialAdj).μ.app A = (monadOf optionAdj).μ.app A := by
  funext oo
  cases oo with
  | none => rfl
  | some o => cases o <;> rfl
-- #endregion

/-! ## Evaluators -/

-- #region fits-iff
/-- The two laws, on elements: honest about `[x]`, and flattening first makes no difference. -/
theorem fits_iff {A : Type} (σ : List A → A) :
    IsAlgebra listM ⟨A, σ⟩ ↔
      (∀ x, σ [x] = x) ∧ (∀ xss, σ (listJoin xss) = σ (xss.map σ)) :=
  ⟨fun h => ⟨congrFun h.unit, congrFun h.mult⟩, fun h => ⟨funext h.1, funext h.2⟩⟩
-- #endregion

-- #region evaluators
def first   : List Nat → Nat | [] => 0 | x :: _ => x
def largest : List Nat → Nat := List.foldr max 0
def average (xs : List Nat) : Nat := xs.sum / xs.length      -- rounded down; `0 / 0` is 0 in Lean
def lastDigit (xs : List Nat) : Nat := xs.sum % 10

#guard first [3, 1, 4] == 3
#guard largest [3, 1, 4] == 4
#guard average [2, 4] == 3
#guard lastDigit [17, 4] == 1
-- #endregion

-- #region refuted
/-- One value is enough to refute a law. -/
example : ¬ IsAlgebra listM ⟨Nat, first⟩ := fun h =>
  absurd (congrFun h.mult [[], [3]]) (by decide)             -- 3 if flattened first, 0 otherwise
example : ¬ IsAlgebra listM ⟨Nat, average⟩ := fun h =>
  absurd (congrFun h.mult [[2, 4], [9]]) (by decide)         -- 5 and 6
example : ¬ IsAlgebra listM ⟨Nat, lastDigit⟩ := fun h =>
  absurd (congrFun h.unit (42 : Nat)) (by decide)                    -- 2, and not 42
-- #endregion

-- #region from-append
/-- For the second law it is enough that joining two lists combines the two values. -/
theorem mult_of_append {A : Type} (σ : List A → A) (op : A → A → A)
    (cons : ∀ x xs, σ (x :: xs) = op x (σ xs))
    (append : ∀ xs ys, σ (xs ++ ys) = op (σ xs) (σ ys)) (xss : List (List A)) :
    σ (listJoin xss) = σ (xss.map σ) := by
  induction xss with
  | nil => rfl
  | cons xs xss ih =>
    show σ (xs ++ listJoin xss) = σ (σ xs :: xss.map σ)
    rw [append, cons, ih]

theorem largest_fits : IsAlgebra listM ⟨Nat, largest⟩ :=
  (fits_iff _).mpr ⟨fun x => Nat.max_zero x,
    mult_of_append largest max (fun _ _ => rfl) fun xs ys => by
      induction xs with
      | nil => exact (Nat.zero_max _).symm
      | cons x xs ih =>
        show max x (largest (xs ++ ys)) = max (max x (largest xs)) (largest ys)
        rw [ih, Nat.max_assoc]⟩
-- #endregion

-- #region length-hom
/-- The length is an *arrow* of algebras: from "join the lists" to "add the numbers". -/
def lengthHom (X : Type) :
    (⟨List X, listJoin⟩ : Algebra listMonad.functor) ⟶ ⟨Nat, List.sum⟩ where
  arrow := List.length
  comm := by
    funext (xss : List (List X))
    show (listJoin xss).length = (xss.map List.length).sum
    induction xss with
    | nil => rfl
    | cons xs xss ih =>
      show (xs ++ listJoin xss).length = xs.length + (xss.map List.length).sum
      rw [List.length_append, ih]
-- #endregion

/-! ## For the exercises -/

-- #region first-nonzero
/-- The first entry that is not 0. If there is none, 0. -/
def firstNonzero : List Nat → Nat := List.foldr (fun x r => if x = 0 then r else x) 0

#guard firstNonzero [0, 0, 3, 1] == 3
#guard firstNonzero [0, 0] == 0
-- #endregion

-- #region digits
/-- Read a list as the digits of a decimal number: `[1, 2, 3] ↦ 123`. -/
def digits : List Nat → Nat := List.foldl (fun n d => 10 * n + d) 0

#guard digits [1, 2, 3] == 123
#guard digits [digits [1, 2], digits [3]] == 123       -- this grouping works …
#guard digits [digits [1], digits [2, 3]] == 33        -- … and this one does not
-- #endregion

end Cats.III.L3_2
