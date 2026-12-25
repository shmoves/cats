/-
Lecture 4.1: Terminal and initial objects. Definitions used by the exercises.
-/
import Cats.I.L2_1.Defs
namespace Cats.I.L4_1
open Cats Cats.I.L2_1

universe u v

/-! ## The Kleisli category of logged functions, once more -/

-- #region logged
/-- The objects are types, in a wrapper, so that Lean does not mix up this category
with the ordinary category of types. -/
structure Logged where
  type : Type

/-- An arrow from `A` to `B` is implemented by a function from `A` to `B × String`. -/
instance loggedCategory : Category Logged where
  Hom A B  := A.type → B.type × String
  id _     := fun a => (a, "")
  comp g f := fun a =>
    let (b, s₁) := f a          -- run the first function
    let (c, s₂) := g b          -- feed its value, not its log, to the second
    (c, s₁ ++ s₂)               -- glue the two logs together
  id_comp f := by funext a; simp
  comp_id f := by funext a; simp
  assoc h g f := by funext a; simp [String.append_assoc]
-- #endregion

/-! ## The definitions -/

section
variable {Obj : Type u} [Category.{u, v} Obj]

-- #region terminal
/-- `T` is terminal: every object `X` has exactly one arrow to `T`. -/
structure IsTerminal (T : Obj) : Prop where
  /-- Existence: at least one arrow `X ⟶ T`. -/
  exist  : ∀ X : Obj, Nonempty (X ⟶ T)
  /-- Uniqueness: at most one, because any two are equal. -/
  unique : ∀ (X : Obj) (f g : X ⟶ T), f = g
-- #endregion

-- #region initial
/-- `I` is initial: every object `X` has exactly one arrow from `I`. -/
structure IsInitial (I : Obj) : Prop where
  exist  : ∀ X : Obj, Nonempty (I ⟶ X)
  unique : ∀ (X : Obj) (f g : I ⟶ X), f = g
-- #endregion

-- #region terminal_iso
/-- Any two terminal objects are isomorphic, and there is only one isomorphism. -/
theorem terminal_iso {A B : Obj} (hA : IsTerminal A) (hB : IsTerminal B) :
    ∃ f : A ⟶ B, IsIso f ∧ ∀ f' : A ⟶ B, IsIso f' → f' = f := by
  obtain ⟨f⟩ := hB.exist A                   -- step 1: B is terminal, so A has an arrow to it
  obtain ⟨g⟩ := hA.exist B                   -- step 2: A is terminal, so B has an arrow to it
  have gf : g ⊚ f = 𝟙 A := hA.unique A _ _   -- step 3: two arrows A ⟶ A, and A is terminal
  have fg : f ⊚ g = 𝟙 B := hB.unique B _ _   -- step 4: two arrows B ⟶ B, and B is terminal
  refine ⟨f, ⟨g, gf, fg⟩, ?_⟩
  intro f' _                                 -- step 5: a second candidate f'
  exact hB.unique A f' f
-- #endregion
end

/-! ## In the category of types -/

-- #region unit-terminal
theorem unit_terminal : IsTerminal (Obj := Type) Unit where
  exist _      := ⟨fun _ => ()⟩         -- ignore the argument, return the only value
  unique _ f g := by funext x; rfl      -- at each x, both values are ()
-- #endregion

-- #region bool-not-terminal
/-- `Bool` has an arrow from every type, but not a unique one. -/
theorem bool_not_terminal : ¬ IsTerminal (Obj := Type) Bool := by
  intro h
  -- two arrows from Unit: "always true" and "always false"
  have e := h.unique Unit (fun _ => true) (fun _ => false)
  -- being equal, they would have equal values at ()
  have : true = false := congrFun e ()
  contradiction
-- #endregion

-- #region empty-initial
theorem empty_initial : IsInitial (Obj := Type) Empty where
  exist _      := ⟨fun x => x.elim⟩     -- the "absurd" function: no case to handle
  unique _ f g := by funext x; exact x.elim
-- #endregion

/-! ## Orders -/

-- #region nat-order
/-- The natural numbers as a category: an arrow `m ⟶ n` is the fact `m ≤ n`. -/
structure NatLe where
  n : Nat

instance : Category NatLe where
  Hom A B   := PLift (A.n ≤ B.n)
  id _      := ⟨Nat.le_refl _⟩
  comp g f  := ⟨Nat.le_trans f.down g.down⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl
-- #endregion

/-! ## The opposite category -/

-- #region op
/-- The same objects, in a wrapper that says "read the arrows backwards". -/
structure Op (Obj : Type u) where
  unop : Obj

instance opCategory {Obj : Type u} [Category.{u, v} Obj] : Category.{u, v} (Op Obj) where
  Hom A B  := B.unop ⟶ A.unop          -- an arrow A ⟶ B here is an arrow B ⟶ A there
  id A     := 𝟙 A.unop
  comp g f := Category.comp (Obj := Obj) f g   -- the order of composition is swapped
  id_comp f := Category.comp_id (Obj := Obj) f
  comp_id f := Category.id_comp (Obj := Obj) f
  assoc h g f := (Category.assoc (Obj := Obj) f g h).symm
-- #endregion

/-! ## Partial functions -/

-- #region partial
/-- Types again, but arrows may fail to give an answer. -/
structure Partial where
  type : Type

instance : Category Partial where
  Hom A B  := A.type → Option B.type
  id _     := fun a => some a
  comp g f := fun a => (f a).bind g     -- `none` stays `none`; `some b` is passed on to g
  id_comp f := by funext a; cases h : f a <;> simp
  comp_id f := rfl
  assoc h g f := by funext a; cases h : f a <;> simp [h]
-- #endregion

end Cats.I.L4_1
