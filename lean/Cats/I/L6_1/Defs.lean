/-
Lecture 6.1: Functors. Definitions used by the exercises.
-/
import Cats.Category
import Cats.Functor
import Cats.I.L2_1.Defs
namespace Cats.I.L6_1
open Cats Cats.I.L2_1

universe u₁ v₁ u₂ v₂ u₃ v₃

variable {C : Type u₁} [Category.{u₁, v₁} C] {D : Type u₂} [Category.{u₂, v₂} D]

/-! ## Two functors that exist for every category -/

-- #region id-functor
/-- The identity functor: leave everything where it is. -/
def idFunctor (C : Type u₁) [Category.{u₁, v₁} C] : Functor C C where
  obj A := A
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl
-- #endregion

-- #region const-functor
/-- The constant functor at `d`: every object goes to `d`, every arrow to `𝟙 d`. -/
def constFunctor (C : Type u₁) [Category.{u₁, v₁} C] (d : D) : Functor C D where
  obj _ := d
  map _ := 𝟙 d
  map_id _ := rfl
  map_comp _ _ := (Category.id_comp (𝟙 d)).symm
-- #endregion

/-! ## Faithful and full: one condition per hom-set -/

-- #region faithful-full
/-- Two different arrows from `A` to `B` never become equal. -/
def Faithful (F : Functor C D) : Prop :=
  ∀ (A B : C) (f g : A ⟶ B), F.map f = F.map g → f = g

/-- Every arrow from `F.obj A` to `F.obj B` comes from an arrow `A ⟶ B`. -/
def Full (F : Functor C D) : Prop :=
  ∀ (A B : C) (k : F.obj A ⟶ F.obj B), ∃ f : A ⟶ B, F.map f = k
-- #endregion

/-! ## The category with one object and one arrow -/

-- #region one
/-- `Unit` has one value, `()`. As a category: one object, one arrow. -/
instance oneCategory : Category Unit where
  Hom _ _ := Unit
  id _ := ()
  comp _ _ := ()
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- To give a functor out of it, choose an object. The rest is forced. -/
def pick (d : D) : Functor Unit D where
  obj _ := d
  map _ := 𝟙 d
  map_id _ := rfl
  map_comp _ _ := (Category.id_comp (𝟙 d)).symm
-- #endregion

/-! ## Three ways to turn something familiar into a category -/

-- #region discrete
/-- The points of `A`, seen as the objects of a category. -/
structure Discrete (A : Type) where
  pt : A

/-- An arrow `a ⟶ b` is a proof that `a` and `b` are the same point.
So there are identities and nothing else. -/
instance {A : Type} : Category (Discrete A) where
  Hom a b := PLift (a = b)
  id _ := ⟨rfl⟩
  comp g f := ⟨f.down.trans g.down⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl
-- #endregion

-- #region preorder
/-- A preorder: a relation `le` that is reflexive and transitive (Lecture 3.1). -/
class Preorder (P : Type) where
  le : P → P → Prop
  refl : ∀ a, le a a
  trans : ∀ {a b c}, le a b → le b c → le a c

/-- The points of `P`, seen as the objects of a category. -/
structure OrderCat (P : Type) where
  pt : P

/-- An arrow `a ⟶ b` is a proof of `a ≤ b`, so there is at most one. -/
instance {P : Type} [Preorder P] : Category (OrderCat P) where
  Hom a b := PLift (Preorder.le a.pt b.pt)
  id a := ⟨Preorder.refl a.pt⟩
  comp g f := ⟨Preorder.trans f.down g.down⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl
-- #endregion

-- #region monoid
/-- A monoid: an associative `mul` with a neutral element `one` (Lecture 3.1). -/
class Monoid (M : Type) where
  one : M
  mul : M → M → M
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)

/-- A category with a single object, called `star`... -/
inductive MonoidCat (M : Type) where
  | star

/-- ...whose arrows are the elements of `M`, composed by multiplying. -/
instance {M : Type} [Monoid M] : Category (MonoidCat M) where
  Hom _ _ := M
  id _ := Monoid.one
  comp g f := Monoid.mul g f
  id_comp := Monoid.one_mul
  comp_id := Monoid.mul_one
  assoc := Monoid.mul_assoc
-- #endregion

/-! ## `Option`, Lean's `Maybe` -/

-- #region option-map
def optionMap {A B : Type} (f : A → B) : Option A → Option B
  | none   => none
  | some x => some (f x)
-- #endregion

-- #region option-functor
def optionFunctor : Functor Type Type where
  obj := Option
  map := optionMap
  map_id   := by intro A; funext v; cases v <;> rfl
  map_comp := by intro A B X g f; funext v; cases v <;> rfl
-- #endregion

-- #region erase-map
/-- The lecture's homework question: what if the second case also answers `none`? -/
def eraseMap {A B : Type} (_f : A → B) : Option A → Option B
  | none   => none
  | some _ => none
-- #endregion

end Cats.I.L6_1
