/-
Lecture III 2.2: SOLUTIONS.
-/
import Cats.III.L2_2.Defs
namespace Cats.III.L2_2.Solutions
open Cats Cats.I.L9_2 Cats.III.L2_1 Cats.III.L2_2
open Cats.I.L10_1 (MonadOn)
open Cats.II.L5_2 (HomAdjunction)
open Cats.II.L6_1 (times power)

universe u₁ v₁ u₂ v₂ u₃ v₃

variable {C : Type u₁} [Category.{u₁, v₁} C] {D : Type u₂} [Category.{u₂, v₂} D]
  {E : Type u₃} [Category.{u₃, v₃} E]

/-! ### Whiskers -/

-- #region whisker_rules
theorem whiskerLeft_vcomp (G : Functor D E) {F F' F'' : Functor C D}
    (α' : NatTrans F' F'') (α : NatTrans F F') :
    whiskerLeft G (α'.vcomp α) = (whiskerLeft G α').vcomp (whiskerLeft G α) :=
  NatTrans.ext fun a => G.map_comp (α'.app a) (α.app a)

theorem whiskerRight_vcomp {G G' G'' : Functor D E} (β' : NatTrans G' G'') (β : NatTrans G G')
    (F : Functor C D) :
    whiskerRight (β'.vcomp β) F = (whiskerRight β' F).vcomp (whiskerRight β F) :=
  NatTrans.ext fun _ => rfl

theorem whiskerLeft_id (G : Functor D E) (F : Functor C D) :
    whiskerLeft G (NatTrans.id F) = NatTrans.id (G.comp F) :=
  NatTrans.ext fun a => G.map_id (F.obj a)
-- #endregion

/-! ### Interchange, by moving dots -/

-- #region interchange_by_sliding
theorem interchange_by_sliding {G G' G'' : Functor D E} {F F' F'' : Functor C D}
    (β' : NatTrans G' G'') (β : NatTrans G G') (α' : NatTrans F' F'') (α : NatTrans F F') :
    (β'.hcomp α').vcomp (β.hcomp α) = (β'.vcomp β).hcomp (α'.vcomp α) := by
  show ((whiskerRight β' F'').vcomp (whiskerLeft G' α')).vcomp
        ((whiskerRight β F').vcomp (whiskerLeft G α)) = _
  rw [vcomp_assoc, ← vcomp_assoc (whiskerLeft G' α')]     -- put the two middle dots together
  rw [← slide]                                            -- exchange their heights
  rw [vcomp_assoc, ← vcomp_assoc (whiskerRight β' F'')]   -- group by strings
  rw [← whiskerRight_vcomp, ← whiskerLeft_vcomp]
  rfl
-- #endregion

/-! ### Two steps with a cost -/

-- #region costs
theorem costs_slide (f g : Nat → Nat × Nat) (x y n : Nat) :
    costLeft f (costRight g ((x, y), n)) = costRight g (costLeft f ((x, y), n)) := by
  show (((f x).1, (g y).1), n + (g y).2 + (f x).2) = (((f x).1, (g y).1), n + (f x).2 + (g y).2)
  rw [Nat.add_right_comm]
-- #endregion

/-! ### Stubs -/

-- #region one_unit
theorem one_unit {T : Functor C C} (μ : NatTrans (T.comp T) T) (η η' : NatTrans (Functor.id C) T)
    (left : μ.vcomp (whiskerRight η T) = NatTrans.id T)
    (right : μ.vcomp (whiskerLeft T η') = NatTrans.id T) : η = η' := by
  have l (a : C) : μ.app a ⊚ η.app (T.obj a) = 𝟙 (T.obj a) := congrArg (fun t => t.app a) left
  have r (a : C) : μ.app a ⊚ T.map (η'.app a) = 𝟙 (T.obj a) := congrArg (fun t => t.app a) right
  apply NatTrans.ext
  intro a
  calc η.app a
      = 𝟙 (T.obj a) ⊚ η.app a                    := (Category.id_comp _).symm
    _ = (μ.app a ⊚ T.map (η'.app a)) ⊚ η.app a   := congrArg (· ⊚ η.app a) (r a).symm  -- put in a stub η'
    _ = μ.app a ⊚ (T.map (η'.app a) ⊚ η.app a)   := Category.assoc _ _ _
    _ = μ.app a ⊚ (η.app (T.obj a) ⊚ η'.app a)   := congrArg (μ.app a ⊚ ·) (η.naturality (η'.app a))
    _ = (μ.app a ⊚ η.app (T.obj a)) ⊚ η'.app a   := (Category.assoc _ _ _).symm
    _ = 𝟙 (T.obj a) ⊚ η'.app a                   := congrArg (· ⊚ η'.app a) (l a)      -- absorb the stub η
    _ = η'.app a                                 := Category.id_comp _
-- #endregion

/-! ### Every picture is a comb -/

-- #region comb
theorem comb_append {A : Type} (op : A → A → A) (e : A)
    (assoc : ∀ x y z, op (op x y) z = op x (op y z)) (left : ∀ x, op e x = x) (xs ys : List A) :
    comb op e (xs ++ ys) = op (comb op e xs) (comb op e ys) := by
  induction xs with
  | nil => exact (left _).symm
  | cons x xs ih =>
    show op x (comb op e (xs ++ ys)) = op (op x (comb op e xs)) (comb op e ys)
    rw [ih, assoc]

theorem top_eq_comb {A : Type} (op : A → A → A) (e : A)
    (assoc : ∀ x y z, op (op x y) z = op x (op y z)) (left : ∀ x, op e x = x)
    (right : ∀ x, op x e = x) (t : Tree A) : t.top op e = comb op e t.bottom := by
  induction t with
  | string x => exact (right x).symm
  | stub => rfl
  | join l r ihl ihr =>
    show op (l.top op e) (r.top op e) = comb op e (l.bottom ++ r.bottom)
    rw [comb_append op e assoc left, ihl, ihr]
-- #endregion

/-! ### A dot that respects the monads -/

-- #region monad_map
theorem toList_unit (A : Type) (x : A) : toList.app A (some x) = [x] := rfl

theorem toList_mult : toList.vcomp flatO = flat.vcomp (toList.hcomp toList) :=
  NatTrans.ext fun A => funext fun m => by
    cases m with
    | none => rfl
    | some m => cases m <;> rfl

theorem first_mult : first.vcomp flat ≠ flatO.vcomp (first.hcomp first) := by
  intro h
  have h' := congrArg (fun α => α.app Nat [[], [7]]) h
  exact absurd h' (by decide : ¬ some 7 = (none : Option Nat))
-- #endregion

/-! ### Currying -/

-- #region curry_adjunction
/-- `A × S → B` against `A → (S → B)`, with both naturality conditions. -/
def curryHom (S : Type) : HomAdjunction (times S) (power S) where
  φ f := fun a s => f (a, s)
  ψ g := fun p => g p.1 p.2
  ψ_φ _ := rfl
  φ_ψ _ := rfl
  target _ _ := rfl
  source _ _ := rfl

example : (curryHom String).toUnit.unit.app Nat (3 : Nat) "x" = (3, "x") := rfl
example : (curryHom String).toUnit.counit.app Nat (String.length, "four") = (4 : Nat) := rfl
-- #endregion

end Cats.III.L2_2.Solutions
