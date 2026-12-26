/-
Lecture III 2.2: string diagrams, part 2. Sliding, whiskering, and the monad in pictures.
Written from scratch; no Mathlib.
-/
import Cats.Horizontal
import Cats.I.L10_2.Defs
import Cats.II.L5_2.Defs
import Cats.II.L6_1.Defs
import Cats.III.L2_1.Defs
namespace Cats.III.L2_2
open Cats Cats.I.L9_2 Cats.III.L2_1
open Cats.I.L10_1 (MonadOn listJoin listMonad)
open Cats.II.L5_2 (HomAdjunction)

universe u v u₁ v₁ u₂ v₂ u₃ v₃

variable {C : Type u₁} [Category.{u₁, v₁} C] {D : Type u₂} [Category.{u₂, v₂} D]
  {E : Type u₃} [Category.{u₃, v₃} E]

/-! ## Two dots, two orders -/

-- #region two-orders
/-- `first` on the left string, `rev` on the right string. The right dot is lower: it acts first. -/
example : listF.map (rev.app Nat) [[1, 2], [3]] = [[2, 1], [3]] := rfl
example : first.app (List Nat) [[2, 1], [3]] = some [2, 1] := rfl

/-- The left dot is lower. -/
example : first.app (List Nat) [[1, 2], [3]] = some [1, 2] := rfl
example : optionF.map (rev.app Nat) (some [1, 2]) = some [2, 1] := rfl
-- #endregion

-- #region greatest-row
/-- Does the row `xs` come before the row `ys` in a dictionary whose letters are numbers? -/
def before : List Nat → List Nat → Bool
  | [],      []      => false
  | [],      _ :: _  => true
  | _ :: _,  []      => false
  | x :: xs, y :: ys => x < y || (x == y && before xs ys)

/-- The row that comes last in the dictionary. It *looks into* the rows. -/
def lastWord : List (List Nat) → Option (List Nat)
  | []          => none
  | row :: rows => some (rows.foldl (fun best r => if before best r then r else best) row)
-- #endregion

-- #region sliding-fails
/-- `rev` below, then `lastWord`. -/
example : lastWord (listF.map (rev.app Nat) [[1, 9], [5, 2]]) = some [9, 1] := rfl
/-- `lastWord` below, then `rev`. -/
example : optionF.map (rev.app Nat) (lastWord [[1, 9], [5, 2]]) = some [2, 5] := rfl
-- #endregion

-- #region interchange-values
/-- Rows first. -/
example : ((first.hcomp first).vcomp (tail.hcomp rev)).app Nat [[1, 2], [3, 4], [5]] = some (some 4) := rfl
/-- Columns first. -/
example : ((first.vcomp tail).hcomp (first.vcomp rev)).app Nat [[1, 2], [3, 4], [5]] = some (some 4) := rfl
-- #endregion

/-! ## Whiskering -/

-- #region whisker-is-hcomp
/-- `G ⋆ α` is short for `id_G ⋆ α`, and `β ⋆ F` for `β ⋆ id_F`. -/
theorem whiskerLeft_eq (G : Functor D E) {F F' : Functor C D} (α : NatTrans F F') :
    whiskerLeft G α = (NatTrans.id G).hcomp α :=
  NatTrans.ext fun a => (Category.id_comp (G.map (α.app a))).symm

theorem whiskerRight_eq {G G' : Functor D E} (β : NatTrans G G') (F : Functor C D) :
    whiskerRight β F = β.hcomp (NatTrans.id F) :=
  NatTrans.ext fun a => by
    show β.app (F.obj a) = β.app (F.obj a) ⊚ G.map (𝟙 (F.obj a))
    rw [G.map_id, Category.comp_id]
-- #endregion

-- #region whisker-values
example : (whiskerLeft listF first).app Nat [[1, 2], [3]] = [some 1, some 3] := rfl
example : (whiskerRight first listF).app Nat [[1, 2], [3]] = some [1, 2] := rfl
-- #endregion

-- #region vcomp-assoc
/-- Three dots on one string need no brackets. -/
theorem vcomp_assoc {F G H K : Functor C D} (γ : NatTrans H K) (β : NatTrans G H) (α : NatTrans F G) :
    (γ.vcomp β).vcomp α = γ.vcomp (β.vcomp α) :=
  NatTrans.ext fun _ => Category.assoc _ _ _
-- #endregion

/-! ## A monad in pictures -/

-- #region monad-laws
variable {T : Functor C C}

/-- The unit on the right string. -/
theorem right_unit_law (M : MonadOn T) : M.μ.vcomp (whiskerLeft T M.η) = NatTrans.id T :=
  NatTrans.ext M.right_unit

/-- The unit on the left string. -/
theorem left_unit_law (M : MonadOn T) : M.μ.vcomp (whiskerRight M.η T) = NatTrans.id T :=
  NatTrans.ext M.left_unit

/-- Join the two strings on the left first, or the two on the right. -/
theorem assoc_law (M : MonadOn T) :
    M.μ.vcomp (whiskerRight M.μ T) = M.μ.vcomp (whiskerLeft T M.μ) :=
  NatTrans.ext M.assoc
-- #endregion

-- #region list-values
/-- The two unit laws and associativity, one step at a time, for lists. -/
example : [1, 2].map (fun x => [x]) = [[1], [2]] ∧ listJoin [[1], [2]] = [1, 2] := by decide
example : [[1, 2]] = (fun xs => [xs]) [1, 2] ∧ listJoin [[1, 2]] = [1, 2] := by decide
example : listJoin [[[1, 2], [3]], [[4]]] = [[1, 2], [3], [4]] := by decide
example : [[[1, 2], [3]], [[4]]].map listJoin = [[1, 2, 3], [4]] := by decide
-- #endregion

-- #region half-joins
/-- Two dots with the ends of `μ`, from two strings `List` to one. Both are natural. -/
def keepFirst {A : Type} : List (List A) → List A
  | []      => []
  | xs :: _ => xs

def heads {A : Type} : List (List A) → List A := List.filterMap List.head?
-- #endregion

theorem keepFirst_natural {A B : Type} (f : A → B) (xss : List (List A)) :
    (keepFirst xss).map f = keepFirst (xss.map (List.map f)) := by cases xss <;> rfl

theorem heads_natural {A B : Type} (f : A → B) (xss : List (List A)) :
    (heads xss).map f = heads (xss.map (List.map f)) := by
  induction xss with
  | nil => rfl
  | cons xs xss ih =>
    cases xs with
    | nil => exact ih
    | cons x _ => exact congrArg (f x :: ·) ih

-- #region half-joins-tests
#guard keepFirst [[1, 2]] == [1, 2]       -- unit on the left string: fine
#guard keepFirst [[1], [2]] == [1]        -- unit on the right string: broken
#guard heads [[1, 2]] == [1]              -- unit on the left string: broken
#guard heads [[1], [2]] == [1, 2]         -- unit on the right string: fine
-- #endregion

/-! ## The same ink in another category -/

-- #region pairs-slide
/-- In types with pairs, strings are types and dots are functions. Dots on two strings slide. -/
theorem pairs_slide {A A' B B' : Type} (f : A → A') (g : B → B') :
    (fun p : A × B' => (f p.1, p.2)) ∘ (fun p : A × B => (p.1, g p.2))
      = (fun p : A' × B => (p.1, g p.2)) ∘ (fun p : A × B => (f p.1, p.2)) := rfl
-- #endregion

-- #region logged-order
/-- A step with a result and a log. -/
def shout (n : Nat) : Nat × String := (n + 1, "f")
def whisper (n : Nat) : Nat × String := (2 * n, "g")

/-- A step on one half of a pair, with the log so far. -/
def onLeft (f : Nat → Nat × String) : (Nat × Nat) × String → (Nat × Nat) × String :=
  fun ((x, y), log) => ((((f x).1), y), log ++ (f x).2)
def onRight (g : Nat → Nat × String) : (Nat × Nat) × String → (Nat × Nat) × String :=
  fun ((x, y), log) => ((x, (g y).1), log ++ (g y).2)

-- The numbers agree. The logs do not.
#guard onLeft shout (onRight whisper ((1, 5), "")) == ((2, 10), "gf")
#guard onRight whisper (onLeft shout ((1, 5), "")) == ((2, 10), "fg")
-- #endregion

-- #region costs
/-- The same with a number for the log: what the step costs. Costs are added. -/
def costLeft (f : Nat → Nat × Nat) : (Nat × Nat) × Nat → (Nat × Nat) × Nat :=
  fun ((x, y), n) => (((f x).1, y), n + (f x).2)
def costRight (g : Nat → Nat × Nat) : (Nat × Nat) × Nat → (Nat × Nat) × Nat :=
  fun ((x, y), n) => ((x, (g y).1), n + (g y).2)
-- #endregion

/-! ## Pictures made of joins and stubs -/

-- #region tree
/-- A picture made of `μ` and `η`, for an ordinary monoid: the shape, with a value on every string
that comes from below. -/
inductive Tree (A : Type) where
  | string (x : A)                    -- a string from the bottom
  | stub                              -- an `η`: a string that starts at a dot
  | join (left right : Tree A)        -- a `μ`

/-- The strings at the bottom, from left to right. Stubs do not reach the bottom. -/
def Tree.bottom {A : Type} : Tree A → List A
  | .string x => [x]
  | .stub     => []
  | .join l r => l.bottom ++ r.bottom

/-- What comes out at the top, if `op` is the multiplication and `e` the unit. -/
def Tree.top {A : Type} (op : A → A → A) (e : A) : Tree A → A
  | .string x => x
  | .stub     => e
  | .join l r => op (l.top op e) (r.top op e)

/-- The standard picture: join from the right, with one stub at the end. -/
def comb {A : Type} (op : A → A → A) (e : A) : List A → A
  | []      => e
  | x :: xs => op x (comb op e xs)
-- #endregion

/-! ## The adjunction, with the letters of part III -/

-- #region hom-letters
/-- `L : C → D` and `R : D → C`. The shared structure lists the category where `R` starts first. -/
example (L : Functor C D) (R : Functor D C) (H : HomAdjunction L R) (a : C) (b : D) :
    (L.obj a ⟶ b) → (a ⟶ R.obj b) := H.φ
example (L : Functor C D) (R : Functor D C) (H : HomAdjunction L R) (a : C) :
    a ⟶ R.obj (L.obj a) := H.φ (𝟙 (L.obj a))
example (L : Functor C D) (R : Functor D C) (H : HomAdjunction L R) (b : D) :
    L.obj (R.obj b) ⟶ b := H.ψ (𝟙 (R.obj b))
-- #endregion

-- #region curry
/-- Translate a function of a pair into a function that returns a function, and back. -/
def curry' {A B S : Type} (f : A × S → B) : A → (S → B) := fun a s => f (a, s)
def uncurry' {A B S : Type} (g : A → (S → B)) : A × S → B := fun p => g p.1 p.2

/-- The translated identities. -/
def pairUp {A S : Type} : A → (S → A × S) := curry' (fun p => p)
def evalAt {B S : Type} : (S → B) × S → B := uncurry' (fun h => h)

example : pairUp 3 "x" = (3, "x") := rfl
example : evalAt (String.length, "four") = 4 := rfl
-- #endregion

end Cats.III.L2_2
