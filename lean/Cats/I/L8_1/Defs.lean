/-
Lecture 8.1: Function objects, exponentials. Definitions used by the exercises.
-/
import Cats.Constructions
import Cats.I.L2_1.Defs
namespace Cats.I.L8_1
open Cats Cats.I.L2_1

universe u v

-- #region hom-is-type
/-- In the category of types, the arrows from `A` to `B` form a type, and that type is again an object. -/
example (A B : Type) : (A ⟶ B) = (A → B) := rfl
-- #endregion

/-! ## Categories with products -/

-- #region products
/-- Every two objects have a chosen product. The last field says that an arrow
into a product is determined by its two components. -/
class HasProducts (Obj : Type u) [Category.{u, v} Obj] where
  prod : Obj → Obj → Obj
  fst  : {A B : Obj} → (prod A B ⟶ A)
  snd  : {A B : Obj} → (prod A B ⟶ B)
  pair : {X A B : Obj} → (X ⟶ A) → (X ⟶ B) → (X ⟶ prod A B)
  fst_pair : ∀ {X A B : Obj} (f : X ⟶ A) (g : X ⟶ B), fst ⊚ pair f g = f
  snd_pair : ∀ {X A B : Obj} (f : X ⟶ A) (g : X ⟶ B), snd ⊚ pair f g = g
  pair_unique : ∀ {X A B : Obj} (m n : X ⟶ prod A B),
    fst ⊚ m = fst ⊚ n → snd ⊚ m = snd ⊚ n → m = n
-- #endregion

export HasProducts (fst snd pair fst_pair snd_pair pair_unique)

/-- `A ⨯ B` is the chosen product of two objects. `A × B` stays Lean's type of pairs. -/
infixr:70 " ⨯ " => HasProducts.prod

section
variable {Obj : Type u} [Category.{u, v} Obj] [HasProducts Obj]

-- #region cross
/-- `f × g`: the product acting on two arrows. Each arrow works on its own component. -/
def cross {A B A' B' : Obj} (f : A ⟶ A') (g : B ⟶ B') : A ⨯ B ⟶ A' ⨯ B' :=
  pair (f ⊚ fst) (g ⊚ snd)
-- #endregion

/-- Identities: `id × id = id`. -/
theorem cross_id (A B : Obj) : cross (𝟙 A) (𝟙 B) = 𝟙 (A ⨯ B) := by
  apply pair_unique
  · rw [cross, fst_pair, Category.id_comp, Category.comp_id]
  · rw [cross, snd_pair, Category.id_comp, Category.comp_id]

/-- `f × g` after a pairing works on each component. -/
theorem cross_pair {X A B A' B' : Obj} (f : A ⟶ A') (g : B ⟶ B') (a : X ⟶ A) (b : X ⟶ B) :
    cross f g ⊚ pair a b = pair (f ⊚ a) (g ⊚ b) := by
  apply pair_unique
  · rw [cross, ← Category.assoc, fst_pair, Category.assoc, fst_pair, fst_pair]
  · rw [cross, ← Category.assoc, snd_pair, Category.assoc, snd_pair, snd_pair]

-- #region cross-comp
/-- Doing `k` and then `h` on the first component, or `h ⊚ k` in one go. -/
theorem cross_comp {Z Z' Z'' : Obj} (A : Obj) (h : Z' ⟶ Z) (k : Z'' ⟶ Z') :
    cross h (𝟙 A) ⊚ cross k (𝟙 A) = cross (h ⊚ k) (𝟙 A) := by
  rw [cross.eq_1 k, cross_pair, cross, Category.assoc, Category.id_comp, Category.id_comp]
-- #endregion

/-! ## Function objects. No elements anywhere in this part. -/

-- #region candidate
/-- The pattern: an object `obj` and an arrow that takes "a function and an argument" to a result. -/
structure Candidate (A B : Obj) where
  obj : Obj
  act : obj ⨯ A ⟶ B
-- #endregion

-- #region factorises
/-- `h` explains the arrow of `c'` by that of `c`: the triangle commutes. -/
def Factorises {A B : Obj} (c' c : Candidate A B) (h : c'.obj ⟶ c.obj) : Prop :=
  c.act ⊚ cross h (𝟙 A) = c'.act
-- #endregion

-- #region function-object
/-- A function object is a candidate `c` such that every candidate factorises through it
(first half) in at most one way (second half). -/
def IsFunctionObject {A B : Obj} (c : Candidate A B) : Prop :=
  (∀ c' : Candidate A B, ∃ h : c'.obj ⟶ c.obj, Factorises c' c h) ∧
  (∀ (c' : Candidate A B) (h k : c'.obj ⟶ c.obj),
    Factorises c' c h → Factorises c' c k → h = k)
-- #endregion

end

/-! ## In the category of types -/

-- #region type-products
instance : HasProducts Type where
  prod A B := A × B
  fst      := fun p => p.1
  snd      := fun p => p.2
  pair f g := fun x => (f x, g x)
  fst_pair _ _ := rfl
  snd_pair _ _ := rfl
  pair_unique m n h₁ h₂ := by
    funext x
    exact Prod.ext (congrFun h₁ x) (congrFun h₂ x)
-- #endregion

-- #region functions
/-- The function type `A → B`, with "apply" as its arrow. -/
def functions (A B : Type) : Candidate (Obj := Type) A B where
  obj := A → B
  act := fun (f, a) => f a
-- #endregion

-- #region tables
/-- Pairs of values, read as lookup tables with an entry for `true` and one for `false`. -/
def tables (B : Type) : Candidate (Obj := Type) Bool B where
  obj := B × B
  act := fun ((t, f), a) => if a then t else f
-- #endregion

/-! ## Currying -/

section
variable {A B C : Type}

-- #region curry
def curry (f : A × B → C) : A → (B → C) :=
  fun a => fun b => f (a, b)

def uncurry (f : A → (B → C)) : A × B → C :=
  fun (a, b) => (f a) b
-- #endregion
end

-- #region times
def times : Nat × Nat → Nat := fun (z, a) => z * a

example : times (5, 3) = 15 := rfl
example : (curry times 5) 3 = 15 := rfl
example : List.map (curry times 5) [1, 2, 3] = [5, 10, 15] := rfl
-- #endregion

-- #region no-brackets
example (A B C : Type) : (A → B → C) = (A → (B → C)) := rfl
example (A B C : Type) (f : A → B → C) (a : A) (b : B) : f a b = (f a) b := rfl
-- #endregion

/-! ## Cartesian closed categories -/

-- #region ccc
/-- Products (inherited), a terminal object `one`, and all function objects. -/
class CartesianClosed (Obj : Type u) [Category.{u, v} Obj] extends HasProducts Obj where
  one     : Obj
  toOne   : (X : Obj) → (X ⟶ one)
  toOne_unique : ∀ {X : Obj} (f g : X ⟶ one), f = g
  /-- `exp A B` is the object written `B^A`. -/
  exp     : Obj → Obj → Obj
  eval    : {A B : Obj} → (exp A B ⨯ A ⟶ B)
  /-- `lam g` is the unique `h` that belongs to `g`. -/
  lam     : {Z A B : Obj} → (Z ⨯ A ⟶ B) → (Z ⟶ exp A B)
  eval_lam   : ∀ {Z A B : Obj} (g : Z ⨯ A ⟶ B), eval ⊚ cross (lam g) (𝟙 A) = g
  lam_unique : ∀ {Z A B : Obj} (h k : Z ⟶ exp A B),
    eval ⊚ cross h (𝟙 A) = eval ⊚ cross k (𝟙 A) → h = k
-- #endregion

export CartesianClosed (one toOne toOne_unique exp eval lam eval_lam lam_unique)

-- #region type-ccc
instance : CartesianClosed Type where
  one     := Unit
  toOne _ := fun _ => ()
  toOne_unique _ _ := by funext x; rfl
  exp A B := A → B
  eval    := fun (f, a) => f a
  lam g   := fun z a => g (z, a)
  eval_lam _ := rfl
  lam_unique h k e := by
    funext z a                -- two functions are equal if they agree everywhere
    exact congrFun e (z, a)
-- #endregion

end Cats.I.L8_1
