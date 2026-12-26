/-
Lecture III 6.1: Profunctors. Definitions used by the chapter and the exercises.
-/
import Cats.End
import Cats.I.L2_1.Defs
import Cats.I.L7_2.Defs
import Cats.II.L4_1.Defs
import Cats.II.L5_2.Defs
import Cats.II.L8_1.Defs
namespace Cats.III.L6_1
open Cats

universe u₁ v₁ u₂ v₂

/-! ## Finitary functors -/

-- #region finitary
/-- Every value of `F X` can be described by finitely many elements of `X`:
a value `s` of `F` over the `n` places `0, …, n-1`, and a function that fills the places. -/
def Finitary (F : Functor Type Type) : Prop :=
  ∀ (X : Type) (t : F.obj X),
    ∃ (n : Nat) (s : F.obj (Fin n)) (x : Fin n → X), F.map (A := Fin n) (B := X) x s = t
-- #endregion

-- #region option-finitary
open Cats.II.L4_1 (optionF listF)

/-- `none` needs no place, `some a` needs one. -/
theorem option_finitary : Finitary optionF := by
  intro X t
  cases t with
  | none   => exact ⟨0, none, fun i => i.elim0, rfl⟩
  | some a => exact ⟨1, some 0, fun _ => a, rfl⟩
-- #endregion

-- #region two-descriptions
/-- One list, two descriptions: three places with three values, or two places with two values. -/
def fill3 : Fin 3 → Nat | 0 => 5 | 1 => 7 | 2 => 5
def fill2 : Fin 2 → Nat | 0 => 5 | 1 => 7

example : listF.map fill3 [0, 1, 2] = [5, 7, 5] := rfl
example : listF.map fill2 [0, 1, 0] = [5, 7, 5] := rfl
-- #endregion

-- #region bounded
/-- Finitely many numbers do not reach all of `Nat`: some number is larger than all of them. -/
theorem bounded : (n : Nat) → (x : Fin n → Nat) → ∃ b, ∀ i, x i < b
  | 0,     _ => ⟨0, fun i => i.elim0⟩
  | n + 1, x => by
    obtain ⟨b, h⟩ := bounded n (fun i => x i.succ)
    refine ⟨b + x 0 + 1, fun i => ?_⟩
    cases i using Fin.cases with
    | zero   => omega
    | succ j => have := h j; omega
-- #endregion

-- #region reader-not-finitary
/-- `Nat → X` is a container, and it is not finitary: the stream 0, 1, 2, … uses every number. -/
theorem reader_not_finitary : ¬ Finitary (homFrom Nat) := by
  intro fin
  obtain ⟨n, s, x, h⟩ := fin Nat (fun k => k)
  obtain ⟨b, small⟩ := bounded n x
  -- at position `b` the stream has the value `b`, but every value of `x` is smaller than `b`
  have here : x (s b) = b := congrFun h b
  have := small (s b)
  omega
-- #endregion

-- #region continuation
/-- `(X → Bool) → Bool`, the functor of the continuation monad with result `Bool`. -/
def contF : Functor Type Type where
  obj X := (X → Bool) → Bool
  map f := fun k p => k (fun a => p (f a))
  map_id _ := rfl
  map_comp _ _ := rfl

open Classical in
/-- "Do all numbers pass the test?" -/
noncomputable def allPass : contF.obj Nat := fun p => decide (∀ k, p k = true)

open Classical in
theorem continuation_not_finitary : ¬ Finitary contF := by
  intro fin
  obtain ⟨n, s, x, h⟩ := fin Nat allPass
  obtain ⟨b, small⟩ := bounded n x
  -- two tests that agree on all the values of `x`: always yes, and yes below `b`
  have agree : (fun i => decide (x i < b)) = (fun _ : Fin n => true) := by
    funext i; exact decide_eq_true (small i)
  have yes : s (fun _ => true) = true :=
    (congrFun h (fun _ => true)).trans (by simp [allPass])
  have no : s (fun i => decide (x i < b)) = false :=
    (congrFun h (fun k => decide (k < b))).trans
      (decide_eq_false (fun all => by have := all b; simp at this))
  rw [agree, yes] at no
  contradiction
-- #endregion

/-! ## Profunctors between two categories -/

-- #region prof-between
/-- A profunctor from two categories: `C` in the place that is turned round, `D` in the other. -/
abbrev ProfBetween (C : Type u₁) [Category.{u₁, v₁} C] (D : Type u₂) [Category.{u₂, v₂} D] :=
  Functor (Op C × D) Type

variable {C : Type u₁} [Category.{u₁, v₁} C] {D : Type u₂} [Category.{u₂, v₂} D]

/-- The set at a pair of objects. -/
abbrev ProfBetween.at (P : ProfBetween C D) (c : C) (d : D) : Type := P.obj (⟨c⟩, d)

/-- Lift a pair of arrows. The first one goes from the new object to the old one. -/
def ProfBetween.dimap (P : ProfBetween C D) {c c' : C} {d d' : D} (f : c' ⟶ c) (g : d ⟶ d') :
    P.at c d → P.at c' d' :=
  P.map (A := (⟨c⟩, d)) (B := (⟨c'⟩, d')) (f, g)

def ProfBetween.lmap (P : ProfBetween C D) {c c' : C} {d : D} (f : c' ⟶ c) :
    P.at c d → P.at c' d := P.dimap f (𝟙 d)

def ProfBetween.rmap (P : ProfBetween C D) {c : C} {d d' : D} (g : d ⟶ d') :
    P.at c d → P.at c d' := P.dimap (𝟙 c) g
-- #endregion

-- #region prof-laws
/-- The two laws of a functor, written with `dimap`. -/
theorem ProfBetween.dimap_id (P : ProfBetween C D) {c : C} {d : D} (r : P.at c d) :
    P.dimap (𝟙 c) (𝟙 d) r = r :=
  congrFun (P.map_id (⟨c⟩, d)) r

theorem ProfBetween.dimap_comp (P : ProfBetween C D) {c c' c'' : C} {d d' d'' : D}
    (f : c' ⟶ c) (f' : c'' ⟶ c') (g : d ⟶ d') (g' : d' ⟶ d'') (r : P.at c d) :
    P.dimap f' g' (P.dimap f g r) = P.dimap (f ⊚ f') (g' ⊚ g) r :=
  (congrFun (P.map_comp (A := (⟨c⟩, d)) (B := (⟨c'⟩, d')) (X := (⟨c''⟩, d'')) (f', g') (f, g)) r).symm
-- #endregion

-- #region prof-halves
/-- `dimap` is its two halves, in either order. -/
theorem ProfBetween.rmap_lmap (P : ProfBetween C D) {c c' : C} {d d' : D}
    (f : c' ⟶ c) (g : d ⟶ d') (r : P.at c d) : P.rmap g (P.lmap f r) = P.dimap f g r := by
  unfold ProfBetween.rmap ProfBetween.lmap
  rw [P.dimap_comp, Category.comp_id, Category.comp_id]

theorem ProfBetween.lmap_rmap (P : ProfBetween C D) {c c' : C} {d d' : D}
    (f : c' ⟶ c) (g : d ⟶ d') (r : P.at c d) : P.lmap f (P.rmap g r) = P.dimap f g r := by
  unfold ProfBetween.rmap ProfBetween.lmap
  rw [P.dimap_comp, Category.id_comp, Category.id_comp]
-- #endregion

-- #region prof-same
/-- With one category in both places we are back at the shared definition `Prof`. -/
example (C : Type u₁) [Category.{u₁, 0} C] : ProfBetween C C = Prof C := rfl

/-- And with types in both places, at the `Profunctor` of Lecture I 7.2. -/
example : ProfBetween Type Type = Cats.I.L7_2.Profunctor := rfl
-- #endregion

/-! ## The ferries -/

section
open Cats.I.L2_1 (Two)

-- #region ferries
inductive Ferry where
  | red | blue | green
deriving DecidableEq

/-- `Two` is the order `lo ≤ hi`. West bank: `lo` is Ash and `hi` is Birch, with the road between them.
East bank: `lo` is Xanten and `hi` is Yarm. -/
def Ferry.dock : Ferry → Two          -- where it starts, on the west bank
  | .red | .blue => .hi
  | .green       => .lo

def Ferry.land : Ferry → Two          -- where it arrives, on the east bank
  | .red | .blue => .lo
  | .green       => .hi

/-- A journey from `c` to `d`: a ferry, a road to its dock, and a road from its landing place. -/
structure Journey (c d : Two) where
  ferry  : Ferry
  before : c ⟶ ferry.dock
  after  : ferry.land ⟶ d

/-- More road in front, more road behind. The ferry stays the same. -/
def ferries : ProfBetween Two Two where
  obj x := Journey x.1.unop x.2
  map φ := fun j => ⟨j.ferry, Category.comp (Obj := Two) j.before φ.1, φ.2 ⊚ j.after⟩
  map_id _ := rfl
  map_comp _ _ := rfl
-- #endregion

-- #region ferries-examples
/-- From Birch to Xanten with the red ferry, without any road. -/
def redTrip : ferries.at .hi .lo := ⟨.red, 𝟙 _, 𝟙 _⟩

/-- From Ash, over Birch, to Xanten and on to Yarm. -/
example : ferries.at .lo .hi := ferries.dimap Cats.I.L2_1.up Cats.I.L2_1.up redTrip

/-- There is no journey from Birch to Xanten with the green ferry: it would need the road backwards. -/
example : ¬ ∃ j : ferries.at .hi .lo, j.ferry = .green := by
  rintro ⟨⟨k, before, after⟩, rfl⟩
  exact before.down.elim
-- #endregion
end

/-! ## Relations and reasons -/

section
variable {C : Type u₁} [Category.{u₁, v₁} C] {D : Type u₂} [Category.{u₂, v₂} D]

-- #region related
/-- Forget the reasons, and keep only whether there is one. -/
def Related (P : ProfBetween C D) (c : C) (d : D) : Prop := Nonempty (P.at c d)

/-- A relation that survives arrows on both sides. -/
def Closed (R : C → D → Prop) : Prop :=
  ∀ {c c' : C} {d d' : D}, (c' ⟶ c) → (d ⟶ d') → R c d → R c' d'

theorem related_closed (P : ProfBetween C D) : Closed (Related P) :=
  fun f g ⟨r⟩ => ⟨P.dimap f g r⟩
-- #endregion

-- #region of-relation
/-- A closed relation as a profunctor: the only possible reason is "because it is so". -/
def ofRelation (R : C → D → Prop) (h : Closed R) : ProfBetween C D where
  obj x := PLift (R x.1.unop x.2)
  map {x y} φ := fun r => ⟨h (c := x.1.unop) (c' := y.1.unop) φ.1 φ.2 r.down⟩
  map_id _ := rfl
  map_comp _ _ := rfl
-- #endregion

end

section
variable {C : Type u₁} [Category.{u₁, 0} C] {D : Type u₂} [Category.{u₂, 0} D]

-- #region arrows-both
/-- `D(L–, –)`: a reason is an arrow `L c ⟶ d`. -/
def arrowsFrom (L : Functor C D) : ProfBetween C D where
  obj x := L.obj x.1.unop ⟶ x.2
  map {x y} φ := fun h => φ.2 ⊚ h ⊚ L.map (A := y.1.unop) (B := x.1.unop) φ.1
  map_id x := by
    funext h
    show 𝟙 x.2 ⊚ h ⊚ L.map (𝟙 x.1.unop) = h
    rw [L.map_id, Category.comp_id, Category.id_comp]
  map_comp {x y z} ψ φ := by
    funext h
    show (ψ.2 ⊚ φ.2) ⊚ h ⊚ L.map (Category.comp (Obj := C) φ.1 ψ.1)
       = ψ.2 ⊚ (φ.2 ⊚ h ⊚ L.map φ.1) ⊚ L.map ψ.1
    rw [L.map_comp]
    simp only [Category.assoc]

/-- `C(–, R–)`: a reason is an arrow `c ⟶ R d`. -/
def arrowsInto (R : Functor D C) : ProfBetween C D where
  obj x := x.1.unop ⟶ R.obj x.2
  map φ := fun h => R.map φ.2 ⊚ Category.comp (Obj := C) h φ.1
  map_id x := by
    funext h
    show R.map (𝟙 x.2) ⊚ Category.comp (Obj := C) h (𝟙 x.1.unop) = h
    rw [R.map_id, Category.comp_id, Category.id_comp]
  map_comp {x y z} ψ φ := by
    funext h
    show R.map (ψ.2 ⊚ φ.2) ⊚ Category.comp (Obj := C) h (Category.comp (Obj := C) φ.1 ψ.1)
       = R.map ψ.2 ⊚ Category.comp (Obj := C) (R.map φ.2 ⊚ Category.comp (Obj := C) h φ.1) ψ.1
    rw [R.map_comp]
    simp only [Category.assoc]
-- #endregion

-- #region arrows-check
example (L : Functor C D) (c : C) (d : D) : (arrowsFrom L).at c d = (L.obj c ⟶ d) := rfl
example (R : Functor D C) (c : C) (d : D) : (arrowsInto R).at c d = (c ⟶ R.obj d) := rfl

/-- With the identity functor, both are the hom-functor. -/
example (c d : C) : (arrowsFrom (Functor.id C)).at c d = (homProf C).at c d := rfl
-- #endregion
end

/-! ## Natural transformations between profunctors -/

section
variable {C : Type u₁} [Category.{u₁, v₁} C] {D : Type u₂} [Category.{u₂, v₂} D]

-- #region one-or-two
/-- One square for every pair of arrows. -/
def SquarePair (P Q : ProfBetween C D) (α : (c : C) → (d : D) → P.at c d → Q.at c d) : Prop :=
  ∀ {c c' : C} {d d' : D} (f : c' ⟶ c) (g : d ⟶ d') (r : P.at c d),
    α c' d' (P.dimap f g r) = Q.dimap f g (α c d r)

/-- One square for every arrow of `C`, with `d` held still. -/
def SquareLeft (P Q : ProfBetween C D) (α : (c : C) → (d : D) → P.at c d → Q.at c d) : Prop :=
  ∀ {c c' : C} {d : D} (f : c' ⟶ c) (r : P.at c d), α c' d (P.lmap f r) = Q.lmap f (α c d r)

/-- One square for every arrow of `D`, with `c` held still. -/
def SquareRight (P Q : ProfBetween C D) (α : (c : C) → (d : D) → P.at c d → Q.at c d) : Prop :=
  ∀ {c : C} {d d' : D} (g : d ⟶ d') (r : P.at c d), α c d' (P.rmap g r) = Q.rmap g (α c d r)
-- #endregion

variable {P Q : ProfBetween C D} {α : (c : C) → (d : D) → P.at c d → Q.at c d}

-- #region one-gives-two
theorem halves_of_pair (h : SquarePair P Q α) : SquareLeft P Q α ∧ SquareRight P Q α :=
  ⟨fun f r => h f (𝟙 _) r, fun g r => h (𝟙 _) g r⟩
-- #endregion

-- #region two-give-one
theorem pair_of_halves (left : SquareLeft P Q α) (right : SquareRight P Q α) : SquarePair P Q α := by
  intro c c' d d' f g r
  calc α c' d' (P.dimap f g r)
      = α c' d' (P.rmap g (P.lmap f r)) := by rw [P.rmap_lmap]
    _ = Q.rmap g (α c' d (P.lmap f r))  := right g _
    _ = Q.rmap g (Q.lmap f (α c d r))   := by rw [left f r]
    _ = Q.dimap f g (α c d r)           := Q.rmap_lmap f g _
-- #endregion

-- #region of-pair
/-- The family with its squares, packed as a natural transformation in the sense of Lecture I 9.1. -/
def ofPair (α : (c : C) → (d : D) → P.at c d → Q.at c d) (h : SquarePair P Q α) : NatTrans P Q where
  app x := α x.1.unop x.2
  naturality {x y} φ := by
    funext r
    exact (h (c := x.1.unop) (c' := y.1.unop) φ.1 φ.2 r).symm

/-- And back: a natural transformation gives one square for every pair. -/
theorem pair_of_nat (β : NatTrans P Q) : SquarePair P Q (fun c d => β.app (⟨c⟩, d)) :=
  fun f g r => (congrFun (β.naturality (A := (⟨_⟩, _)) (B := (⟨_⟩, _)) (f, g)) r).symm
-- #endregion
end

section
open Cats.I.L2_1 (Two)

-- #region fare
/-- Numbers that no road changes: the constant profunctor. -/
def numbers : ProfBetween Two Two where
  obj _ := Nat
  map _ := fun n => n
  map_id _ := rfl
  map_comp _ _ := rfl

/-- What the ferry costs. The roads are free. -/
def fare (c d : Two) (j : ferries.at c d) : Nat :=
  match j.ferry with
  | .red => 3 | .blue => 5 | .green => 4

theorem fare_natural : SquarePair ferries numbers fare := fun _ _ _ => rfl
-- #endregion
end

/-! ## In a program -/

-- #region lawful
open Cats.I.L7_2 (HasDimap)

/-- The two promises that the Haskell class cannot state. -/
class LawfulDimap (P : Type → Type → Type) [HasDimap P] : Prop where
  dimap_id : ∀ {A B : Type} (r : P A B), HasDimap.dimap (fun a : A => a) (fun b : B => b) r = r
  dimap_comp : ∀ {A A' A'' B B' B'' : Type} (f : A' → A) (f' : A'' → A') (g : B → B') (g' : B' → B'')
    (r : P A B), HasDimap.dimap f' g' (HasDimap.dimap f g r) =
      HasDimap.dimap (fun a => f (f' a)) (fun b => g' (g b)) r

/-- An instance with both laws is a profunctor on types. -/
def ofDimap (P : Type → Type → Type) [HasDimap P] [LawfulDimap P] : ProfBetween Type Type where
  obj x := P x.1.unop x.2
  map φ := HasDimap.dimap φ.1 φ.2
  map_id _ := by funext r; exact LawfulDimap.dimap_id r
  map_comp ψ φ := by funext r; exact (LawfulDimap.dimap_comp φ.1 ψ.1 φ.2 ψ.2 r).symm
-- #endregion

-- #region partial
/-- Functions that may have no answer, `A → Option B`. -/
abbrev Partial (A B : Type) : Type := A → Option B

instance : HasDimap Partial where
  dimap f g h := fun a' => (h (f a')).map g

/-- Division of 100, for numbers other than 0. -/
def share : Partial Nat Nat := fun n => if n = 0 then none else some (100 / n)

/-- New keys: words, translated by their length. New values: even or not. -/
def shareW : Partial (List Char) Bool := HasDimap.dimap List.length (fun m => m % 2 == 0) share

example : shareW ['f', 'o', 'u', 'r'] = some false := rfl    -- 4, then 25, then odd
example : shareW ['t', 'w'] = some true := rfl               -- 2, then 50, then even
example : shareW [] = none := rfl                            -- 0, no answer
-- #endregion

end Cats.III.L6_1
