/-
Lecture 7.2: Monoidal categories, functoriality of algebraic data types, profunctors.
Definitions used by the exercises.
-/
import Cats.Constructions
namespace Cats.I.L7_2
open Cats

universe u v u₁ v₁ u₂ v₂ u₃ v₃

/-! ## Monoidal categories -/

-- #region iso
/-- An isomorphism with its inverse and both round trips, in any category. -/
structure Iso {C : Type u} [Category.{u, v} C] (A B : C) where
  to      : A ⟶ B
  back    : B ⟶ A
  back_to : back ⊚ to = 𝟙 A
  to_back : to ⊚ back = 𝟙 B
-- #endregion

-- #region monoidal
/-- What you must supply: a tensor, a unit, and three families of isomorphisms. -/
structure Tensor (C : Type u) [Category.{u, v} C] where
  bi    : Bifunctor C C C
  unit  : C
  assoc : ∀ X Y Z : C, Iso (bi.obj (bi.obj (X, Y), Z)) (bi.obj (X, bi.obj (Y, Z)))
  left  : ∀ X : C, Iso (bi.obj (unit, X)) X
  right : ∀ X : C, Iso (bi.obj (X, unit)) X
-- #endregion

section
variable {C : Type u} [Category.{u, v} C]

-- #region tensor-names
/-- `T.ob X Y` is X ⊗ Y for objects, `T.ar f g` is f ⊗ g for arrows. -/
abbrev Tensor.ob (T : Tensor C) (X Y : C) : C := T.bi.obj (X, Y)

abbrev Tensor.ar (T : Tensor C) {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') :
    T.ob X Y ⟶ T.ob X' Y' := T.bi.map (A := (X, Y)) (B := (X', Y')) (f, g)
-- #endregion

-- #region coherent
/-- What you must check: the isomorphisms fit the arrows, and fit each other. -/
structure Tensor.Coherent (T : Tensor C) : Prop where
  -- mapping first and rebracketing first give the same result
  assoc_map : ∀ {X X' Y Y' Z Z' : C} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z'),
    (T.assoc X' Y' Z').to ⊚ T.ar (T.ar f g) h = T.ar f (T.ar g h) ⊚ (T.assoc X Y Z).to
  left_map  : ∀ {X X' : C} (f : X ⟶ X'),
    (T.left X').to ⊚ T.ar (𝟙 T.unit) f = f ⊚ (T.left X).to
  right_map : ∀ {X X' : C} (f : X ⟶ X'),
    (T.right X').to ⊚ T.ar f (𝟙 T.unit) = f ⊚ (T.right X).to
  -- two ways to remove a unit from the middle
  triangle  : ∀ X Y : C,
    T.ar (𝟙 X) (T.left Y).to ⊚ (T.assoc X T.unit Y).to = T.ar (T.right X).to (𝟙 Y)
  -- two routes from ((WX)Y)Z to W(X(YZ))
  pentagon  : ∀ W X Y Z : C,
    (T.assoc W X (T.ob Y Z)).to ⊚ (T.assoc (T.ob W X) Y Z).to =
      T.ar (𝟙 W) (T.assoc X Y Z).to ⊚ (T.assoc W (T.ob X Y) Z).to
        ⊚ T.ar (T.assoc W X Y).to (𝟙 Z)
-- #endregion
end

-- #region bifunctors
/-- The two bifunctors of Lecture 7.1: pairs, and sums. -/
def timesF : Bifunctor Type Type Type where
  obj X := X.1 × X.2
  map h := fun (a, b) => (h.1 a, h.2 b)
  map_id _ := rfl
  map_comp _ _ := rfl

def plusF : Bifunctor Type Type Type where
  obj X := X.1 ⊕ X.2
  map h := fun
    | .inl a => .inl (h.1 a)
    | .inr b => .inr (h.2 b)
  map_id _ := by funext s; cases s <;> rfl
  map_comp _ _ := by funext s; cases s <;> rfl
-- #endregion

-- #region types-times
/-- Types with pairs: the tensor is `×`, the unit is `Unit`. -/
def times : Tensor Type where
  bi   := timesF
  unit := Unit
  assoc _ _ _ := { to   := fun ((a, b), c) => (a, (b, c))
                   back := fun (a, (b, c)) => ((a, b), c)
                   back_to := rfl, to_back := rfl }
  left _  := { to   := fun ((), a) => a
               back := fun a => ((), a)
               back_to := rfl, to_back := rfl }
  right _ := { to   := fun (a, ()) => a
               back := fun a => (a, ())
               back_to := rfl, to_back := rfl }

theorem times_coherent : times.Coherent where
  assoc_map _ _ _  := rfl
  left_map _       := rfl
  right_map _      := rfl
  triangle _ _     := rfl
  pentagon _ _ _ _ := rfl
-- #endregion

-- #region these
/-- One, or the other, or both. -/
inductive These (A B : Type) where
  | this (a : A)
  | that (b : B)
  | both (a : A) (b : B)
-- #endregion

/-! ## Functors from building blocks -/

-- #region const
/-- A container for `A`s that never holds one. It holds a `K` instead. -/
structure Const (K A : Type) where
  val : K

def mapConst {K A B : Type} (_ : A → B) : Const K A → Const K B
  | ⟨k⟩ => ⟨k⟩
-- #endregion

-- #region identity
/-- A container that always holds exactly one `A`. -/
structure Identity (A : Type) where
  val : A

def mapIdentity {A B : Type} (f : A → B) : Identity A → Identity B
  | ⟨a⟩ => ⟨f a⟩
-- #endregion

-- #region constF
/-- The constant functor from Lecture 6.1, on types. Every arrow goes to an identity. -/
def constF (K : Type) : Functor Type Type where
  obj _ := K
  map _ := 𝟙 K
  map_id _ := rfl
  map_comp _ _ := rfl
-- #endregion

section
variable {C : Type u₁} [Category.{u₁, v₁} C] {D : Type u₂} [Category.{u₂, v₂} D]
  {E : Type u₃} [Category.{u₃, v₃} E]

-- #region pairing
/-- Run two functors side by side on the same input. -/
def pairing (G : Functor C D) (H : Functor C E) : Functor C (D × E) where
  obj A := (G.obj A, H.obj A)
  map f := (G.map f, H.map f)
  map_id A := by rw [G.map_id, H.map_id]; rfl
  map_comp g f := by rw [G.map_comp, H.map_comp]; rfl
-- #endregion
end

-- #region maybeF
/-- `Option`, assembled: "either nothing or an A". There is nothing left to prove. -/
def maybeF : Functor Type Type := plusF.comp (pairing (constF Unit) (Functor.id Type))

example : maybeF.obj Nat = (Unit ⊕ Nat) := rfl
example (f : Nat → Bool) : maybeF.map f (.inl ()) = .inl () := rfl
example (f : Nat → Bool) (n : Nat) : maybeF.map f (.inr n) = .inr (f n) := rfl
-- #endregion

-- #region recipe
/-- Recipes for data types with one hole. The four constructors are the building blocks. -/
inductive Recipe where
  | const (K : Type)
  | hole
  | times (p q : Recipe)
  | plus  (p q : Recipe)

/-- The type constructor that a recipe describes. -/
def Recipe.type : Recipe → Type → Type
  | const K,   _ => K
  | hole,      A => A
  | times p q, A => p.type A × q.type A
  | plus p q,  A => p.type A ⊕ q.type A

/-- "deriving Functor": one line for each building block. -/
def Recipe.map {A B : Type} (f : A → B) : (r : Recipe) → r.type A → r.type B
  | const _,   k       => k
  | hole,      a       => f a
  | times p q, (x, y)  => (p.map f x, q.map f y)
  | plus p _,  .inl x  => .inl (p.map f x)
  | plus _ q,  .inr y  => .inr (q.map f y)
-- #endregion

-- #region recipe-example
/-- `Bool × (A + A × A)`: a flag, and one or two values. -/
def sample : Recipe := .times (.const Bool) (.plus .hole (.times .hole .hole))

example : sample.type Nat = (Bool × (Nat ⊕ Nat × Nat)) := rfl
example (f : Nat → Char) (x y : Nat) :
    sample.map f (true, .inr (x, y)) = (true, .inr (f x, f y)) := rfl
-- #endregion

/-! ## Contravariant functors -/

-- #region into
/-- Functions into a fixed type `R`. The type that varies is the argument. -/
def Into (R A : Type) : Type := A → R

def contramap {R A B : Type} (f : B → A) (p : Into R A) : Into R B :=
  fun b => p (f b)
-- #endregion

-- #region words
def isLong : Into Bool (List Char) := fun word => word.length > 3

/-- Write a number as that many stars. -/
def stars : Nat → List Char := fun n => List.replicate n '*'

/-- A test on words becomes a test on numbers. `stars` goes from numbers to words. -/
def manyStars : Into Bool Nat := contramap stars isLong

example : manyStars 5 = true := rfl
example : manyStars 2 = false := rfl
-- #endregion

-- #region intoF
/-- The same thing as an ordinary functor. Its source is the opposite category. -/
def intoF (R : Type) : Functor (Op Type) Type where
  obj A := Into R A.unop
  map f := contramap f
  map_id _ := rfl
  map_comp _ _ := rfl
-- #endregion

-- #region contravariant
class Contravariant (F : Type → Type) where
  contramap : {A B : Type} → (B → A) → (F A → F B)
-- #endregion

-- #region compare
/-- A comparison: "does the first come before the second, or tie with it?" -/
def Compare (A : Type) : Type := A → A → Bool
-- #endregion

-- #region codec
/-- Writes an `A` as text, and reads it back if the text makes sense. -/
structure Codec (A : Type) where
  encode : A → String
  decode : String → Option A
-- #endregion

/-! ## Profunctors -/

-- #region profunctor
/-- Against the arrows in the first argument, along with them in the second. -/
abbrev Profunctor := Functor (Op Type × Type) Type
-- #endregion

-- #region dimap
class HasDimap (P : Type → Type → Type) where
  dimap : {A A' B B' : Type} → (A' → A) → (B → B') → (P A B → P A' B')

instance : HasDimap (fun A B => A → B) where
  dimap f g h := fun a' => g (h (f a'))
-- #endregion

-- #region arrowP
/-- The function type is a profunctor. `φ` is a pair of functions, the first one turned round. -/
def arrowP : Profunctor where
  obj X := X.1.unop → X.2
  map φ := fun h a' => φ.2 (h (φ.1 a'))
  map_id _ := rfl
  map_comp _ _ := rfl
-- #endregion

-- #region lmap-rmap
/-- Change only the argument, or only the result. The other place gets an identity. -/
def lmap (P : Profunctor) {A A' B : Type} (f : A' → A) : P.obj (⟨A⟩, B) → P.obj (⟨A'⟩, B) :=
  P.map (A := (⟨A⟩, B)) (B := (⟨A'⟩, B)) (f, 𝟙 B)

def rmap (P : Profunctor) {A B B' : Type} (g : B → B') : P.obj (⟨A⟩, B) → P.obj (⟨A⟩, B') :=
  P.map (A := (⟨A⟩, B)) (B := (⟨A⟩, B')) (𝟙 (⟨A⟩ : Op Type), g)

example {A A' B : Type} (f : A' → A) (h : A → B) : lmap arrowP f h = h ∘ f := rfl
example {A B B' : Type} (g : B → B') (h : A → B) : rmap arrowP g h = g ∘ h := rfl
-- #endregion

end Cats.I.L7_2
