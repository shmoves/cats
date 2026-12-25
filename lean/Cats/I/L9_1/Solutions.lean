/-
Lecture 9.1: SOLUTIONS.
-/
import Cats.I.L9_1.Defs
namespace Cats.I.L9_1.Solutions
open Cats Cats.I.L9_1 Cats.I.L2_1

universe u₁ v₁ u₂ v₂
variable {C : Type u₁} [Category.{u₁, v₁} C] {D : Type u₂} [Category.{u₂, v₂} D]

/-! ### Squares -/

-- #region squares
/-- Any family makes the squares of identities commute. -/
theorem square_id (F G : Functor C D) (app : (A : C) → (F.obj A ⟶ G.obj A)) (A : C) :
    G.map (𝟙 A) ⊚ app A = app A ⊚ F.map (𝟙 A) := by
  rw [G.map_id, F.map_id, Category.id_comp, Category.comp_id]

/-- If the squares of `f` and `g` commute, so does the square of `g ⊚ f`. -/
theorem square_comp (F G : Functor C D) (app : (A : C) → (F.obj A ⟶ G.obj A))
    {A B X : C} (g : B ⟶ X) (f : A ⟶ B)
    (sf : G.map f ⊚ app A = app B ⊚ F.map f)
    (sg : G.map g ⊚ app B = app X ⊚ F.map g) :
    G.map (g ⊚ f) ⊚ app A = app X ⊚ F.map (g ⊚ f) := by
  calc G.map (g ⊚ f) ⊚ app A
      = (G.map g ⊚ G.map f) ⊚ app A   := by rw [G.map_comp]
    _ = G.map g ⊚ (G.map f ⊚ app A)   := by rw [Category.assoc]
    _ = G.map g ⊚ (app B ⊚ F.map f)   := by rw [sf]
    _ = (G.map g ⊚ app B) ⊚ F.map f   := by rw [Category.assoc]
    _ = (app X ⊚ F.map g) ⊚ F.map f   := by rw [sg]
    _ = app X ⊚ F.map (g ⊚ f)         := by rw [Category.assoc, F.map_comp]
-- #endregion

-- #region epi_determines
theorem epi_determines {F G : Functor C D} (α β : NatTrans F G) {A B : C} (f : A ⟶ B)
    (epi : Epi (F.map f)) (h : α.app A = β.app A) : α.app B = β.app B := by
  apply epi
  rw [← α.naturality, ← β.naturality, h]
-- #endregion

/-! ### Natural isomorphisms -/

-- #region inverse_natural
/-- If every component has an inverse, the inverses are natural too. -/
def inverseNat {F G : Functor C D} (α : NatTrans F G)
    (inv : (A : C) → (G.obj A ⟶ F.obj A))
    (left : ∀ A, inv A ⊚ α.app A = 𝟙 (F.obj A))
    (right : ∀ A, α.app A ⊚ inv A = 𝟙 (G.obj A)) : NatTrans G F where
  app := inv
  naturality {A B} f := by
    calc F.map f ⊚ inv A
        = 𝟙 _ ⊚ (F.map f ⊚ inv A)                 := by rw [Category.id_comp]
      _ = (inv B ⊚ α.app B) ⊚ (F.map f ⊚ inv A)   := by rw [left B]
      _ = inv B ⊚ ((α.app B ⊚ F.map f) ⊚ inv A)   := by rw [Category.assoc, Category.assoc]
      _ = inv B ⊚ ((G.map f ⊚ α.app A) ⊚ inv A)   := by rw [α.naturality]
      _ = inv B ⊚ (G.map f ⊚ (α.app A ⊚ inv A))   := by rw [Category.assoc]
      _ = inv B ⊚ (G.map f ⊚ 𝟙 _)                 := by rw [right A]
      _ = inv B ⊚ G.map f                         := by rw [Category.comp_id]
-- #endregion

-- #region switch_no_iso
theorem switch_no_iso (α : NatTrans swapF stillF) : ¬ IsNatIso α := by
  intro ⟨β, h⟩
  -- the square of the switch: `α` gives the same answer for `false` and for `true`
  have same : α.app .dot false = α.app .dot true :=
    congrFun (α.naturality (A := .dot) (B := .dot) true) false
  -- but `β` undoes `α`
  have back : ∀ b : Bool, β.app .dot (α.app .dot b) = b := fun b => congrFun (h .dot).1 b
  have : false = true := by rw [← back false, same, back true]
  contradiction
-- #endregion

/-! ### Polymorphic functions -/

-- #region safeTail
/-- Fill in the function first. Then `naturality` has to be about `Option` after `List`. -/
def safeTail {A : Type} : List A → Option (List A)
  | []      => none
  | _ :: xs => some xs

def safeTailNat : NatTrans listF (optionF.comp listF) where
  app _ := safeTail
  naturality f := by
    funext xs
    cases xs <;> rfl
-- #endregion

-- #region reverse_natural
/-- Useful: `List.map_cons`, `List.reverse_cons`, `List.map_append`. -/
theorem reverse_natural {A B : Type} (f : A → B) (xs : List A) :
    List.map f xs.reverse = (List.map f xs).reverse := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    calc List.map f (x :: xs).reverse
        = List.map f (xs.reverse ++ [x])            := by rw [List.reverse_cons]
      _ = List.map f xs.reverse ++ List.map f [x]   := by rw [List.map_append]
      _ = (List.map f xs).reverse ++ [f x]          := by rw [ih]; rfl
      _ = (f x :: List.map f xs).reverse            := by rw [List.reverse_cons]
      _ = (List.map f (x :: xs)).reverse            := by rw [List.map_cons]
-- #endregion

-- #region sort_not_natural
theorem sort_not_natural :
    ¬ ∃ α : NatTrans listF listF, α.app Nat = sortNat := by
  intro ⟨α, h⟩
  -- the square of `n ↦ 1 - n`, which turns the order around
  have sq := congrFun (α.naturality (A := Nat) (B := Nat) (fun n => 1 - n)) [0, 1]
  rw [h] at sq
  have sq' : [1, 0] = [0, 1] := sq
  exact absurd sq' (by decide)
-- #endregion

-- #region flatten
/-- Two layers of `Option` become one. -/
def flattenNat : NatTrans (optionF.comp optionF) optionF where
  app _ := fun
    | some m => m
    | none   => none
  naturality f := by
    funext m
    cases m <;> rfl
-- #endregion

-- #region reverseIf_natural
/-- Useful: `unfold reverseIf`, `List.length_map`, `split`, `List.map_reverse`. -/
theorem reverseIf_natural (p : Nat → Bool) {A B : Type} (f : A → B) (xs : List A) :
    List.map f (reverseIf p xs) = reverseIf p (List.map f xs) := by
  unfold reverseIf
  rw [List.length_map]          -- the rule sees the same length on both sides
  split
  · exact List.map_reverse
  · rfl
-- #endregion

-- #region filter_free
/-- Not a naturality square, but still a theorem for free. Proof by induction. -/
theorem filter_free {A B : Type} (f : A → B) (p : B → Bool) (xs : List A) :
    List.filter p (List.map f xs) = List.map f (List.filter (fun a => p (f a)) xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, List.filter_cons, List.filter_cons, ih]
    split <;> rfl
-- #endregion

/-! ### Two arguments, and one value -/

-- #region fst_natural
/-- Two functors from pairs of types to types: "take both" and "take the first". -/
def bothF : Bifunctor Type Type Type where
  obj P := P.1 × P.2
  map h := fun x => (h.1 x.1, h.2 x.2)
  map_id _ := rfl
  map_comp _ _ := rfl

def firstF : Bifunctor Type Type Type where
  obj P := P.1
  map h := h.1
  map_id _ := rfl
  map_comp _ _ := rfl

def fstNat : NatTrans bothF firstF where
  app _ := fun x => x.1
  naturality h := by
    rfl
-- #endregion

-- #region reader_determined
/-- The component at `R`, used on the identity, decides everything. -/
theorem reader_determined {R : Type} {G : Functor Type Type} (α : NatTrans (readerF R) G)
    (A : Type) (g : R → A) : α.app A g = G.map g (α.app R (fun r => r)) := by
  exact (congrFun (α.naturality g) (fun r => r)).symm
-- #endregion

end Cats.I.L9_1.Solutions
