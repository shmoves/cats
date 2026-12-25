/-
Lecture 3.2: SOLUTIONS. Spoilers! Work in `Exercises.lean` first.
-/
import Cats.I.L3_2.Defs
namespace Cats.I.L3_2.Solutions
open Cats Cats.I.L3_2

/-! ### Inclusion is a partial order -/

-- #region incl
theorem incl_refl {U : Type} (S : Sub U) : S.Incl S := by
  intro x hx
  exact hx

theorem incl_trans {U : Type} (S T V : Sub U) (h₁ : S.Incl T) (h₂ : T.Incl V) :
    S.Incl V := by
  intro x hx
  exact h₂ x (h₁ x hx)

/-- Useful: `funext x` for equality of functions, `propext` to get `p = q` from `p ↔ q`. -/
theorem incl_antisymm {U : Type} (S T : Sub U) (h₁ : S.Incl T) (h₂ : T.Incl S) :
    S = T := by
  funext x
  exact propext ⟨h₁ x, h₂ x⟩
-- #endregion

/-! ### Appending to the log so far, or returning your own message -/

-- #region extend
/-- Ordinary composition of the extended functions is the new composition.
Useful: `String.append_assoc : s₁ ++ s₂ ++ s₃ = s₁ ++ (s₂ ++ s₃)`. -/
theorem extend_compose {A B C : Type} (f : A → B × String) (g : B → C × String) :
    extend (compose f g) = extend g ∘ extend f := by
  funext (a, log)
  -- both sides have the same value; compare the logs
  exact Prod.ext rfl String.append_assoc.symm

/-- Nothing is lost by extending: start with an empty log to get `f` back.
Useful: `String.empty_append : "" ++ s = s`. -/
theorem extend_empty {A B : Type} (f : A → B × String) (a : A) :
    extend f (a, "") = f a := by
  exact Prod.ext rfl String.empty_append
-- #endregion

/-! ### The laws of the category need the laws of the monoid -/

-- #region needed
/-- If the recipe is associative, then so is the operation on logs.
Useful: feed in functions `Unit → Unit × M` that log a fixed message. -/
theorem assoc_needed {M : Type} (op : M → M → M)
    (h : ∀ (k g f : Unit → Unit × M),
      wcomp op (wcomp op k g) f = wcomp op k (wcomp op g f)) :
    ∀ x y z, op (op x y) z = op x (op y z) := by
  intro x y z
  have h' := h (fun _ => ((), z)) (fun _ => ((), y)) (fun _ => ((), x))
  -- evaluate both sides at the only input, and look at the logs
  exact (congrArg Prod.snd (congrFun h' ())).symm

/-- If some function is an identity for the recipe, then its message is a unit. -/
theorem unit_needed {M : Type} (op : M → M → M) (i : Unit → Unit × M)
    (hl : ∀ f : Unit → Unit × M, wcomp op i f = f)
    (hr : ∀ f : Unit → Unit × M, wcomp op f i = f) :
    ∀ x, op x (i ()).2 = x ∧ op (i ()).2 x = x := by
  intro x
  constructor
  · exact congrArg Prod.snd (congrFun (hl (fun _ => ((), x))) ())
  · exact congrArg Prod.snd (congrFun (hr (fun _ => ((), x))) ())
-- #endregion

/-! ### Ordinary functions inside the new category -/

-- #region quiet
theorem quiet_id (A : Type) : quiet (fun a : A => a) = Category.id (Obj := Writer String) A := by
  rfl

theorem quiet_comp {A B C : Type} (g : B → C) (f : A → B) :
    quiet (fun a => g (f a)) = quiet g ⊚ quiet f := by
  funext a
  -- the right-hand log is "" ++ ""
  exact Prod.ext rfl String.empty_append.symm
-- #endregion

/-! ### What has been said cannot be unsaid -/

-- #region not_iso
/-- Useful: apply `congrFun` at `true`, then `congrArg` with `Prod.snd` and `String.length`.
`String.length_append : (s ++ t).length = s.length + t.length`. -/
theorem negate_not_iso : ¬ L2_1.IsIso negateK := by
  intro ⟨g, hg, _⟩
  -- the log of g ⊚ negateK at true starts with "not ", but it should be empty
  have h : "not " ++ (g false).2 = "" := congrArg Prod.snd (congrFun hg true)
  have hlen := congrArg String.length h
  rw [String.length_append] at hlen
  have h4 : "not ".length = 4 := by decide
  have h0 : "".length = 0 := by decide
  omega
-- #endregion

/-! ### Functions that may have no answer -/

-- #region option
/-- Fill in the three laws. Useful: `cases h : f a <;> simp [optComp, h]`. -/
instance partialCategory : Category Partial where
  Hom  := fun (A B : Type) => A → Option B
  id   := fun (A : Type) (a : A) => some a
  comp g f := optComp g f
  id_comp f := by
    funext a
    show optComp some f a = f a
    cases h : f a <;> simp [optComp, h]
  comp_id f := by
    rfl
  assoc h g f := by
    funext a
    show optComp (optComp h g) f a = optComp h (optComp g f) a
    cases hf : f a <;> simp [optComp, hf]
-- #endregion

/-! ### Relations -/

-- #region rel
/-- `A → (B → Prop)`: an embellished function that returns a whole subset of `B`. -/
instance relCategory : Category Rel where
  Hom  := fun (A B : Type) => A → B → Prop
  id   := fun (A : Type) (a a' : A) => a = a'
  comp S R := fun a c => ∃ b, R a b ∧ S b c
  id_comp R := by
    funext a b
    apply propext
    constructor
    · intro ⟨b', hR, hb⟩
      exact hb ▸ hR
    · intro hR
      exact ⟨b, hR, rfl⟩
  comp_id R := by
    funext a b
    apply propext
    constructor
    · intro ⟨a', ha, hR⟩
      exact ha ▸ hR
    · intro hR
      exact ⟨a, rfl, hR⟩
  assoc T S R := by
    funext a d
    apply propext
    constructor
    · intro ⟨b, hR, c, hS, hT⟩
      exact ⟨c, ⟨b, hR, hS⟩, hT⟩
    · intro ⟨c, ⟨b, hR, hS⟩, hT⟩
      exact ⟨b, hR, c, hS, hT⟩
-- #endregion

/-! ### All at once -/

-- #region recipe
/-- Every recipe gives a category. Each law of the category is one law of the recipe. -/
instance kleisliCategory {M : Type → Type} (R : Recipe M) : Category (Kleisli R) where
  Hom  := fun (A B : Type) => A → M B
  id   := fun (A : Type) (a : A) => R.plain a
  comp g f := fun a => R.andThen (f a) g
  id_comp f := by
    funext a
    exact R.andThen_plain (f a)
  comp_id f := by
    funext a
    exact R.plain_andThen a f
  assoc h g f := by
    funext a
    exact (R.andThen_assoc (f a) g h).symm
-- #endregion

-- #region recipe-examples
def optionRecipe : Recipe Option where
  plain a := some a
  andThen m f := match m with
    | none   => none
    | some a => f a
  plain_andThen _ _ := rfl
  andThen_plain m := by cases m <;> rfl
  andThen_assoc m _ _ := by cases m <;> rfl

def logRecipe (M : Type) [Monoid M] : Recipe (fun A => A × M) where
  plain a := (a, Monoid.unit)
  andThen m f := ((f m.1).1, Monoid.op m.2 (f m.1).2)
  plain_andThen _ _ := Prod.ext rfl (Monoid.unit_left _)
  andThen_plain _ := Prod.ext rfl (Monoid.unit_right _)
  andThen_assoc _ _ _ := Prod.ext rfl (Monoid.assoc _ _ _)
-- #endregion

end Cats.I.L3_2.Solutions
