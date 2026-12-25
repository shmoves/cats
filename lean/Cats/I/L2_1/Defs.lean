/-
Lecture 2.1: Functions, epimorphisms. Definitions used by the exercises.
-/
import Cats.Category
namespace Cats.I.L2_1
open Cats

universe u v

/-! ## Set-theory hat: definitions that mention elements -/

-- #region relation
/-- A relation picks out some pairs `(a, b)`: for each pair it is a yes/no question. -/
def Relation (A B : Type) : Type := A → B → Prop

/-- At least one arrow leaves every `a`. -/
def Relation.Total {A B : Type} (R : Relation A B) : Prop :=
  ∀ a, ∃ b, R a b

/-- At most one arrow leaves every `a`. -/
def Relation.SingleValued {A B : Type} (R : Relation A B) : Prop :=
  ∀ a b₁ b₂, R a b₁ → R a b₂ → b₁ = b₂

/-- The graph of a function is a relation... -/
def graph {A B : Type} (f : A → B) : Relation A B := fun a b => f a = b

/-- ...and it always passes both tests. -/
theorem graph_total {A B : Type} (f : A → B) : (graph f).Total :=
  fun a => ⟨f a, rfl⟩

theorem graph_singleValued {A B : Type} (f : A → B) : (graph f).SingleValued :=
  fun _ _ _ h₁ h₂ => h₁.symm.trans h₂
-- #endregion

-- #region inj-surj
def Injective {A B : Type} (f : A → B) : Prop :=
  ∀ x₁ x₂ : A, f x₁ = f x₂ → x₁ = x₂

def Surjective {A B : Type} (f : A → B) : Prop :=
  ∀ y : B, ∃ x : A, f x = y
-- #endregion

/-! ## Category hat: definitions that mention only arrows, `⊚` and `𝟙` -/

-- #region iso
/-- `f` is an isomorphism if some `g` undoes it on both sides. -/
def IsIso {Obj : Type u} [Category.{u, v} Obj] {A B : Obj} (f : A ⟶ B) : Prop :=
  ∃ g : B ⟶ A, g ⊚ f = 𝟙 A ∧ f ⊚ g = 𝟙 B
-- #endregion

-- #region epi
/-- `f` is an epimorphism if it can be cancelled on the right. -/
def Epi {Obj : Type u} [Category.{u, v} Obj] {A B : Obj} (f : A ⟶ B) : Prop :=
  ∀ (C : Obj) (g₁ g₂ : B ⟶ C), g₁ ⊚ f = g₂ ⊚ f → g₁ = g₂
-- #endregion

/-- `f` is a monomorphism if it can be cancelled on the left (Lecture 2.2). -/
def Mono {Obj : Type u} [Category.{u, v} Obj] {A B : Obj} (f : A ⟶ B) : Prop :=
  ∀ (C : Obj) (g₁ g₂ : C ⟶ A), f ⊚ g₁ = f ⊚ g₂ → g₁ = g₂

/-! ## A category whose arrows are not functions -/

-- #region poset
/-- Two objects, `lo` and `hi`. -/
inductive Two where
  | lo | hi

/-- An arrow `A ⟶ B` is nothing but the fact "A ≤ B". There is none from `hi` to `lo`. -/
def Two.le : Two → Two → Prop
  | .hi, .lo => False
  | _,   _   => True

instance : Category Two where
  Hom A B := PLift (Two.le A B)
  id A    := ⟨by cases A <;> trivial⟩
  comp {A B C} g f := ⟨by
    cases A <;> cases B <;> cases C <;>
      first | trivial | exact f.down.elim | exact g.down.elim⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- The only non-identity arrow. -/
def up : Two.lo ⟶ Two.hi := ⟨trivial⟩
-- #endregion

end Cats.I.L2_1
