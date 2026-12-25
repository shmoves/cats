/-
Lecture 5.1: Coproducts, sum types. Definitions used by the exercises.
-/
import Cats.Category
import Cats.I.L2_1.Defs
namespace Cats.I.L5_1
open Cats Cats.I.L2_1

universe u v

/-! ## The two universal constructions, in any category -/

section
variable {Obj : Type u} [Category.{u, v} Obj]

-- #region product
/-- `C` with projections `p`, `q` is a product of `A` and `B`. -/
structure IsProduct {A B C : Obj} (p : C ⟶ A) (q : C ⟶ B) : Prop where
  /-- Every candidate `(C', p', q')` has at least one mediating arrow into `C`... -/
  exists_med : ∀ (C' : Obj) (p' : C' ⟶ A) (q' : C' ⟶ B),
    ∃ m : C' ⟶ C, p ⊚ m = p' ∧ q ⊚ m = q'
  /-- ...and at most one: arrows into `C` that agree after `p` and after `q` are equal. -/
  unique : ∀ (C' : Obj) (m₁ m₂ : C' ⟶ C),
    p ⊚ m₁ = p ⊚ m₂ → q ⊚ m₁ = q ⊚ m₂ → m₁ = m₂
-- #endregion

-- #region coproduct
/-- `C` with injections `i`, `j` is a coproduct of `A` and `B`. -/
structure IsCoproduct {A B C : Obj} (i : A ⟶ C) (j : B ⟶ C) : Prop where
  /-- Every candidate `(C', i', j')` has at least one mediating arrow out of `C`... -/
  exists_med : ∀ (C' : Obj) (i' : A ⟶ C') (j' : B ⟶ C'),
    ∃ m : C ⟶ C', m ⊚ i = i' ∧ m ⊚ j = j'
  /-- ...and at most one: arrows out of `C` that agree on `i` and on `j` are equal. -/
  unique : ∀ (C' : Obj) (m₁ m₂ : C ⟶ C'),
    m₁ ⊚ i = m₂ ⊚ i → m₁ ⊚ j = m₂ ⊚ j → m₁ = m₂
-- #endregion

end

-- #region op
/-- The same objects as `Obj`, in a wrapper, so that Lean knows which category is meant. -/
structure Op (Obj : Type u) where
  unop : Obj

/-- The opposite category: an arrow `A ⟶ B` is an old arrow from `B` to `A`. -/
instance opCategory {Obj : Type u} [Category.{u, v} Obj] : Category.{u, v} (Op Obj) where
  Hom A B  := B.unop ⟶ A.unop
  id A     := 𝟙 A.unop
  comp g f := f ⊚ g            -- the order of composition is reversed as well
  id_comp f := Category.comp_id (Obj := Obj) f
  comp_id f := Category.id_comp (Obj := Obj) f
  assoc h g f := (Category.assoc (Obj := Obj) f g h).symm

/-- A coproduct is a product in the opposite category. Nothing has to be computed:
after unfolding, both sides are the same statement. -/
theorem coproduct_iff_op_product {Obj : Type u} [Category.{u, v} Obj] {A B C : Obj}
    (i : A ⟶ C) (j : B ⟶ C) :
    IsCoproduct i j ↔
      IsProduct (Obj := Op Obj) (A := ⟨A⟩) (B := ⟨B⟩) (C := ⟨C⟩) i j :=
  ⟨fun h => ⟨fun C' => h.exists_med C'.unop, fun C' => h.unique C'.unop⟩,
   fun h => ⟨fun C' => h.exists_med ⟨C'⟩, fun C' => h.unique ⟨C'⟩⟩⟩
-- #endregion

/-! ## Sum types -/

-- #region either
/-- A value is `left a` for some `a : A`, or `right b` for some `b : B`. Nothing else. -/
inductive Either (A B : Type) where
  | left  (a : A)
  | right (b : B)
-- #endregion

-- #region lecture-f
/-- The function from the board: "positive?" for an integer, the boolean itself for a boolean. -/
def toBool : Int ⊕ Bool → Bool
  | .inl n => decide (n > 0)
  | .inr b => b

example : toBool (.inl 5)    = true  := by decide
example : toBool (.inl (-2)) = false := by decide
example : toBool (.inr true) = true  := rfl
-- #endregion

-- #region copair
/-- One function for each side gives one function on the sum. This is `[f, g]`. -/
def copair {A B C : Type} (f : A → C) (g : B → C) : A ⊕ B → C
  | .inl a => f a
  | .inr b => g b

/-- The two triangles hold by definition: this is how `match` computes. -/
example {A B C : Type} (f : A → C) (g : B → C) : copair f g ∘ Sum.inl = f := rfl
example {A B C : Type} (f : A → C) (g : B → C) : copair f g ∘ Sum.inr = g := rfl

/-- The function from the board is a mediating arrow. -/
example : toBool = copair (fun n => decide (n > 0)) id := by
  funext s
  cases s <;> rfl
-- #endregion

-- #region colour
inductive Colour where
  | red | black | blue
-- #endregion

-- #region point
/-- Three spellings of "two numbers". -/
abbrev PlainPair := Float × Float

inductive Point where
  | P (x : Float) (y : Float)

structure PointR where
  x : Float
  y : Float

example : Float → Float → Point := Point.P    -- the constructor is a function
example : PointR → Float        := PointR.x   -- the field name is a projection

/-- Different types, same content: we can go back and forth without losing anything. -/
def toPair   (r : PointR) : PlainPair := (r.x, r.y)
def fromPair (p : PlainPair) : PointR := { x := p.1, y := p.2 }

example (r : PointR)    : fromPair (toPair r) = r := rfl
example (p : PlainPair) : toPair (fromPair p) = p := rfl
-- #endregion

-- #region option
/-- `Option A` is `Unit ⊕ A` with friendlier names. -/
def optionToSum {A : Type} : Option A → Unit ⊕ A
  | none   => .inl ()
  | some a => .inr a

def sumToOption {A : Type} : Unit ⊕ A → Option A
  | .inl () => none
  | .inr a  => some a

example {A : Type} (o : Option A) : sumToOption (optionToSum o) = o := by cases o <;> rfl
example {A : Type} (s : Unit ⊕ A) : optionToSum (sumToOption s) = s := by cases s <;> rfl
-- #endregion

/-! ## Subsets of a fixed type, ordered by inclusion -/

-- #region subsets
/-- A subset of `X`, given by its membership test. -/
structure Subset (X : Type) where
  mem : X → Prop

/-- An arrow `S ⟶ T` is the fact "every element of `S` is in `T`". At most one such arrow. -/
instance (X : Type) : Category (Subset X) where
  Hom S T  := PLift (∀ x, S.mem x → T.mem x)
  id _     := ⟨fun _ h => h⟩
  comp g f := ⟨fun x h => g.down x (f.down x h)⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

def union {X : Type} (S T : Subset X) : Subset X := ⟨fun x => S.mem x ∨ T.mem x⟩

def inUnionLeft  {X : Type} (S T : Subset X) : S ⟶ union S T := ⟨fun _ h => Or.inl h⟩
def inUnionRight {X : Type} (S T : Subset X) : T ⟶ union S T := ⟨fun _ h => Or.inr h⟩
-- #endregion

/-! ## Forgetting a tag -/

-- #region flatten
/-- What happens if "missing" and "present, but empty" are both stored as null. -/
def flatten {A : Type} : Option (Option A) → Option A
  | none   => none
  | some o => o
-- #endregion

-- #region tagged
/-- What sort of payload goes with each tag. -/
def Payload (A B : Type) : Bool → Type
  | false => A
  | true  => B

/-- A tag, together with a payload whose type depends on the tag. -/
def Tagged (A B : Type) : Type := (tag : Bool) × Payload A B tag
-- #endregion

end Cats.I.L5_1
