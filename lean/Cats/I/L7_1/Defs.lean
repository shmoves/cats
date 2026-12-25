/-
Lecture 7.1: Functoriality, bifunctors. Definitions used by the exercises.
-/
import Cats.Constructions
import Cats.I.L2_1.Defs
namespace Cats.I.L7_1
open Cats Cats.I.L2_1

universe u₁ v₁ u₂ v₂ u₃ v₃

variable {C : Type u₁} [Category.{u₁, v₁} C] {D : Type u₂} [Category.{u₂, v₂} D]
  {E : Type u₃} [Category.{u₃, v₃} E]

/-! ## Composing functors, and `Cat` -/

-- #region cat
/-- A small category: the objects form a `Type`, and so do the arrows between any two of them.
`str` (for "structure") is the category structure on those objects. -/
structure SmallCat where
  Obj : Type
  str : Category.{0, 0} Obj

/-- Lets Lean find the category structure of `𝒞.Obj` by itself. -/
instance (𝒞 : SmallCat) : Category.{0, 0} 𝒞.Obj := 𝒞.str

/-- The category of small categories. The objects are categories, the arrows are functors. -/
instance catOfCats : Category SmallCat where
  Hom 𝒞 𝒟 := Functor 𝒞.Obj 𝒟.Obj
  id 𝒞     := Functor.id 𝒞.Obj
  comp G F := G.comp F
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl
-- #endregion

-- #region cat-size
/-- `SmallCat` does not live in `Type`, but one level higher. So it cannot be the `Obj` of a
`SmallCat`: the category of small categories is not one of its own objects. -/
example : Type 1 := SmallCat
-- #endregion

-- #region faithful-full
def Faithful (F : Functor C D) : Prop :=
  ∀ (A B : C) (f g : A ⟶ B), F.map f = F.map g → f = g

def Full (F : Functor C D) : Prop :=
  ∀ (A B : C) (k : F.obj A ⟶ F.obj B), ∃ f : A ⟶ B, F.map f = k
-- #endregion

/-! ## Two layers of container -/

-- #region option-list
def optionF : Functor Type Type where
  obj := Option
  map := Option.map
  map_id _     := by funext m; cases m <;> rfl
  map_comp _ _ := by funext m; cases m <;> rfl

def listF : Functor Type Type where
  obj := List
  map := List.map
  map_id _     := by funext xs; exact List.map_id xs
  map_comp g f := by funext xs; exact (List.map_map (g := g) (f := f)).symm
-- #endregion

-- #region safe-tail
/-- The list without its first element, if there is a first element. -/
def safeTail {A : Type} : List A → Option (List A)
  | []      => none
  | _ :: xs => some xs
-- #endregion

-- #region two-layers
/-- "Maybe after List". On objects: `A ↦ Option (List A)`. -/
def optionList : Functor Type Type := optionF.comp listF

/-- On arrows: `map` after `map`. The outer one belongs to `Option`, the inner one to `List`. -/
example {A B : Type} (f : A → B) : optionList.map f = Option.map (List.map f) := rfl

def sq (n : Nat) : Nat := n * n

example : optionList.map sq (safeTail [1, 2, 3]) = some [4, 9] := rfl
example : optionList.map sq (safeTail [])        = none        := rfl
-- #endregion

/-! ## Functors of two arguments -/

-- #region pair-second
/-- Fix the first type `E`. What is left is a functor of the second type. -/
def pairWith (E : Type) : Functor Type Type where
  obj A := E × A
  map f := fun (e, x) => (e, f x)
  map_id _     := rfl
  map_comp _ _ := rfl
-- #endregion

-- #region product-arrow
/-- An arrow of `Type × Type` is a pair of functions. Nothing is applied to anything yet. -/
example : ((Nat, Bool) : Type × Type) ⟶ (Bool, String) :=
  (fun n => n % 2 == 0, fun b => if b then "yes" else "no")
-- #endregion

-- #region pair-bifunctor
/-- The pair type as a functor from `Type × Type` to `Type`.
`(f, g)` is an arrow of the product category; the result is one function between pair types. -/
def pairBi : Bifunctor Type Type Type where
  obj P := P.1 × P.2
  map h := fun (a, b) => (h.1 a, h.2 b)
  map_id _     := rfl
  map_comp _ _ := rfl
-- #endregion

-- #region bimap-class
/-- Haskell's class `Bifunctor`, in Lean. `F` takes two types. The laws are not included. -/
class HasBimap (F : Type → Type → Type) where
  bimap : {A A' B B' : Type} → (A → A') → (B → B') → (F A B → F A' B')

instance : HasBimap Prod where
  bimap f g := fun (a, b) => (f a, g b)

instance : HasBimap Sum where
  bimap f g
    | .inl a => .inl (f a)
    | .inr b => .inr (g b)

example : HasBimap.bimap (· + 1) not (4, true) = (5, false) := rfl
-- #endregion

/-! ## Functorial in each argument, and in both -/

-- #region separate
/-- A mapping of two arguments that is a functor in each argument while the other is held fixed.
`left f B` moves the first argument, `right A g` moves the second. -/
structure Separate (C : Type u₁) [Category.{u₁, v₁} C] (D : Type u₂) [Category.{u₂, v₂} D]
    (E : Type u₃) [Category.{u₃, v₃} E] where
  obj   : C → D → E
  left  : {A A' : C} → (A ⟶ A') → (B : D) → (obj A B ⟶ obj A' B)
  right : (A : C) → {B B' : D} → (B ⟶ B') → (obj A B ⟶ obj A B')
  left_id    : ∀ A B, left (𝟙 A) B = 𝟙 (obj A B)
  left_comp  : ∀ {A₁ A₂ A₃ : C} (f' : A₂ ⟶ A₃) (f : A₁ ⟶ A₂) (B : D),
                 left (f' ⊚ f) B = left f' B ⊚ left f B
  right_id   : ∀ A B, right A (𝟙 B) = 𝟙 (obj A B)
  right_comp : ∀ (A : C) {B₁ B₂ B₃ : D} (g' : B₂ ⟶ B₃) (g : B₁ ⟶ B₂),
                 right A (g' ⊚ g) = right A g' ⊚ right A g

/-- The missing condition: the two ways round the square agree. -/
def Separate.Interchange (S : Separate C D E) : Prop :=
  ∀ {A A' : C} {B B' : D} (f : A ⟶ A') (g : B ⟶ B'),
    S.right A' g ⊚ S.left f B = S.left f B' ⊚ S.right A g
-- #endregion

-- #region buttons
/-- One button. There is a single object, and an arrow is a number of presses. -/
inductive Button where
  | panel

instance : Category Button where
  Hom _ _ := Nat
  id _ := 0
  comp m n := n + m
  id_comp := Nat.add_zero
  comp_id := Nat.zero_add
  assoc _ _ _ := (Nat.add_assoc _ _ _).symm

/-- `n` presses of a button, as an arrow. -/
def press (n : Nat) : Button.panel ⟶ Button.panel := n

def addN    (m x : Nat) : Nat := x + m
def doubleN (n x : Nat) : Nat := x * 2 ^ n

/-- Pressing m times and then n times is pressing m + n times. True for each button by itself. -/
theorem addN_add (m n x : Nat) : addN (m + n) x = addN n (addN m x) :=
  (Nat.add_assoc x m n).symm
theorem doubleN_add (m n x : Nat) : doubleN (m + n) x = doubleN n (doubleN m x) := by
  rw [doubleN, doubleN, doubleN, Nat.pow_add, Nat.mul_assoc]

/-- A display showing a number. The left button adds 1 per press, the right one doubles. -/
def display : Separate Button Button Type where
  obj _ _ := Nat
  left m _        := addN m
  right _ {_ _} n := doubleN n
  left_id _ _     := rfl
  left_comp m' m _ := by funext x; exact addN_add m m' x
  right_id _ _    := by funext x; exact Nat.mul_one x
  right_comp _ {_ _ _} n' n := by funext x; exact doubleN_add n n' x

/-- Press each button once, starting from 3. The order matters. -/
example : (display.right .panel (press 1) ⊚ display.left (press 1) .panel) (3 : Nat) = (8 : Nat) := rfl
example : (display.left (press 1) .panel ⊚ display.right .panel (press 1)) (3 : Nat) = (7 : Nat) := rfl

/-- So the two functors do not fit together. -/
theorem display_not_interchange : ¬ display.Interchange := by
  intro h
  have h₃ : (8 : Nat) = 7 := congrFun (h (press 1) (press 1)) (3 : Nat)
  contradiction
-- #endregion

/-! ## Functions that keep a log (Lecture 3.2) -/

-- #region logged
/-- What may serve as a log: a monoid (Lecture 3.1). -/
class Log (M : Type) where
  op   : M → M → M
  unit : M
  assoc      : ∀ x y z, op (op x y) z = op x (op y z)
  unit_left  : ∀ x, op unit x = x
  unit_right : ∀ x, op x unit = x

/-- The types again, under a new name, so that Lean knows we mean logged functions. -/
def Logged (_M : Type) : Type 1 := Type

instance loggedCategory (M : Type) [Log M] : Category (Logged M) where
  Hom  := fun (A B : Type) => A → B × M
  id   := fun (A : Type) (a : A) => (a, Log.unit)
  comp g f := fun a => ((g (f a).1).1, Log.op (f a).2 (g (f a).1).2)
  id_comp f := by funext a; exact Prod.ext rfl (Log.unit_right _)
  comp_id f := by funext a; exact Prod.ext rfl (Log.unit_left _)
  assoc h g f := by funext a; exact Prod.ext rfl (Log.assoc _ _ _).symm
-- #endregion

-- #region logged-pair
/-- Pairs of values, with one logged function acting on one half at a time. -/
def loggedPair (M : Type) [Log M] : Separate (Logged M) (Logged M) (Logged M) where
  obj := fun (A B : Type) => (A × B : Type)
  left  f _ := fun (a, b) => (((f a).1, b), (f a).2)
  right _ {_ _} g := fun (a, b) => ((a, (g b).1), (g b).2)
  left_id _ _ := rfl
  left_comp _ _ _ := rfl
  right_id _ _ := rfl
  right_comp _ _ _ _ _ _ := rfl
-- #endregion

/-! ## Products and coproducts in any category, as chosen data -/

-- #region chosen-product
/-- A chosen product of `A` and `B`, with its universal property (Lecture 4.2).
`pair f g` is the arrow written ⟨f, g⟩. -/
structure ProductOf (A B : C) where
  obj : C
  p : obj ⟶ A
  q : obj ⟶ B
  pair   : {X : C} → (X ⟶ A) → (X ⟶ B) → (X ⟶ obj)
  p_pair : ∀ {X : C} (f : X ⟶ A) (g : X ⟶ B), p ⊚ pair f g = f
  q_pair : ∀ {X : C} (f : X ⟶ A) (g : X ⟶ B), q ⊚ pair f g = g
  unique : ∀ {X : C} (m n : X ⟶ obj), p ⊚ m = p ⊚ n → q ⊚ m = q ⊚ n → m = n
-- #endregion

-- #region times
/-- `f × g`: the unique arrow with `p' ⊚ (f × g) = f ⊚ p` and `q' ⊚ (f × g) = g ⊚ q`. -/
def times {A A' B B' : C} (P : ProductOf A B) (P' : ProductOf A' B')
    (f : A ⟶ A') (g : B ⟶ B') : P.obj ⟶ P'.obj :=
  P'.pair (f ⊚ P.p) (g ⊚ P.q)

theorem p_times {A A' B B' : C} (P : ProductOf A B) (P' : ProductOf A' B')
    (f : A ⟶ A') (g : B ⟶ B') : P'.p ⊚ times P P' f g = f ⊚ P.p := P'.p_pair _ _

theorem q_times {A A' B B' : C} (P : ProductOf A B) (P' : ProductOf A' B')
    (f : A ⟶ A') (g : B ⟶ B') : P'.q ⊚ times P P' f g = g ⊚ P.q := P'.q_pair _ _
-- #endregion

-- #region times-laws
theorem times_id {A B : C} (P : ProductOf A B) :
    times P P (𝟙 A) (𝟙 B) = 𝟙 P.obj := by
  apply P.unique                      -- both sides are arrows into a product
  · rw [p_times, Category.id_comp, Category.comp_id]
  · rw [q_times, Category.id_comp, Category.comp_id]

theorem times_comp {A A' A'' B B' B'' : C}
    (P : ProductOf A B) (P' : ProductOf A' B') (P'' : ProductOf A'' B'')
    (f' : A' ⟶ A'') (f : A ⟶ A') (g' : B' ⟶ B'') (g : B ⟶ B') :
    times P P'' (f' ⊚ f) (g' ⊚ g) = times P' P'' f' g' ⊚ times P P' f g := by
  apply P''.unique
  · rw [p_times, ← Category.assoc, p_times, Category.assoc, Category.assoc, p_times]
  · rw [q_times, ← Category.assoc, q_times, Category.assoc, Category.assoc, q_times]
-- #endregion

-- #region times-bifunctor
/-- "For each pair, give me the product." From such a choice we get a bifunctor. -/
def productBifunctor (prod : (A B : C) → ProductOf A B) : Bifunctor C C C where
  obj P := (prod P.1 P.2).obj
  map {P Q} h := times (prod P.1 P.2) (prod Q.1 Q.2) h.1 h.2
  map_id _ := times_id _
  map_comp _ _ := times_comp _ _ _ _ _ _ _
-- #endregion

-- #region chosen-coproduct
/-- A chosen coproduct of `A` and `B` (Lecture 5.1). `copair f g` is the arrow written [f, g]. -/
structure CoproductOf (A B : C) where
  obj : C
  i : A ⟶ obj
  j : B ⟶ obj
  copair   : {X : C} → (A ⟶ X) → (B ⟶ X) → (obj ⟶ X)
  copair_i : ∀ {X : C} (f : A ⟶ X) (g : B ⟶ X), copair f g ⊚ i = f
  copair_j : ∀ {X : C} (f : A ⟶ X) (g : B ⟶ X), copair f g ⊚ j = g
  unique   : ∀ {X : C} (m n : obj ⟶ X), m ⊚ i = n ⊚ i → m ⊚ j = n ⊚ j → m = n
-- #endregion

-- #region plus
/-- `f + g`: the unique arrow with `(f + g) ⊚ i = i' ⊚ f` and `(f + g) ⊚ j = j' ⊚ g`. -/
def plus {A A' B B' : C} (S : CoproductOf A B) (S' : CoproductOf A' B')
    (f : A ⟶ A') (g : B ⟶ B') : S.obj ⟶ S'.obj :=
  S.copair (S'.i ⊚ f) (S'.j ⊚ g)

theorem plus_i {A A' B B' : C} (S : CoproductOf A B) (S' : CoproductOf A' B')
    (f : A ⟶ A') (g : B ⟶ B') : plus S S' f g ⊚ S.i = S'.i ⊚ f := S.copair_i _ _

theorem plus_j {A A' B B' : C} (S : CoproductOf A B) (S' : CoproductOf A' B')
    (f : A ⟶ A') (g : B ⟶ B') : plus S S' f g ⊚ S.j = S'.j ⊚ g := S.copair_j _ _
-- #endregion

/-! ## The product of two categories is a product in the sense of Lecture 4.2 -/

-- #region projections
/-- The two projections out of a product category. -/
def fstF : Functor (C × D) C where
  obj P := P.1
  map h := h.1
  map_id _     := rfl
  map_comp _ _ := rfl

def sndF : Functor (C × D) D where
  obj P := P.2
  map h := h.2
  map_id _     := rfl
  map_comp _ _ := rfl
-- #endregion

end Cats.I.L7_1
