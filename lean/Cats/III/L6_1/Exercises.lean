/-
Lecture III 6.1: EXERCISES. Replace each `sorry` with a proof or a definition.

Open the `lean/` folder in VS Code (with the Lean 4 extension), or run `lake build` in it.
A finished exercise makes the "declaration uses `sorry`" warning disappear.

For a profunctor `P : ProfBetween C D`:
  `P.at c d`                 the set of reasons at the pair (c, d)
  `P.dimap f g r`            lift `f : c' ⟶ c` and `g : d ⟶ d'`, and apply the result to `r : P.at c d`
  `P.lmap f r`, `P.rmap g r` the same with an identity in the other place
  `P.dimap_id r`             `P.dimap (𝟙 _) (𝟙 _) r = r`
  `P.dimap_comp f f' g g' r` `P.dimap f' g' (P.dimap f g r) = P.dimap (f ⊚ f') (g' ⊚ g) r`
  `P.rmap_lmap f g r`, `P.lmap_rmap f g r`   both orders of the halves are `P.dimap f g r`
-/
import Cats.III.L6_1.Defs
namespace Cats.III.L6_1.Exercises
open Cats Cats.III.L6_1
open Cats.I.L2_1 (Surjective)
open Cats.I.L7_2 (HasDimap)
open Cats.II.L4_1 (listF)
open Cats.II.L5_2 (HomAdjunction)
open Cats.II.L8_1 (shape)

universe u₁ v₁ u₂ v₂

/-! ### Finitary functors -/

-- #region list_finitary
theorem list_finitary : Finitary listF := by
  sorry
-- #endregion

-- #region containers
/-- Finitely many positions in every shape are enough. -/
theorem shape_finitary {S : Type} {P : S → Type}
    (few : ∀ s, ∃ (n : Nat) (e : Fin n → P s), Surjective e) : Finitary (shape S P) := by
  sorry

/-- And they are necessary. -/
theorem positions_finite {S : Type} {P : S → Type} (fin : Finitary (shape S P)) (s : S) :
    ∃ (n : Nat) (e : Fin n → P s), Surjective e := by
  sorry
-- #endregion

/-! ### Relations and reasons -/

section
variable {C : Type u₁} [Category.{u₁, v₁} C] {D : Type u₂} [Category.{u₂, v₂} D]

-- #region round_trip
/-- From a relation to a profunctor and back: nothing is lost. -/
theorem relation_back (R : C → D → Prop) (h : Closed R) (c : C) (d : D) :
    Related (ofRelation R h) c d ↔ R c d := by
  sorry

/-- From a profunctor to a relation and back: every reason becomes "because it is so". -/
def forgetReason (P : ProfBetween C D) : NatTrans P (ofRelation (Related P) (related_closed P)) where
  app := sorry
  naturality := sorry
-- #endregion

-- #region same_number
/-- Go along `g` and come back along its inverse: every reason is the old one again. -/
theorem there_and_back (P : ProfBetween C D) {c : C} {d d' : D} (g : d ⟶ d') (g' : d' ⟶ d)
    (h : g' ⊚ g = 𝟙 d) (r : P.at c d) : P.rmap g' (P.rmap g r) = r := by
  sorry
-- #endregion

-- #region fix_left
/-- Hold the key still. What is left is a functor on `D`. -/
def fixLeft (P : ProfBetween C D) (c : C) : Functor D Type where
  obj d := P.at c d
  map g := sorry
  map_id := sorry
  map_comp := sorry

/-- A functor on `D` as a profunctor that does not look at the key. -/
def ignoreLeft (F : Functor D Type) : ProfBetween C D where
  obj x := F.obj x.2
  map := sorry
  map_id := sorry
  map_comp := sorry
-- #endregion

end

/-! ### In a program -/

-- #region lawful
instance : LawfulDimap Partial where
  dimap_id := sorry
  dimap_comp := sorry

/-- A function that counts how often it has been adapted. -/
def Counted (A B : Type) : Type := (A → B) × Nat

instance : HasDimap Counted where
  dimap f g r := (fun a' => g (r.1 (f a')), r.2 + 1)

/-- The type of `dimap` is right, and still this is no profunctor. -/
theorem counted_not_lawful : ¬ LawfulDimap Counted := by
  sorry
-- #endregion

/-! ### Natural transformations between profunctors -/

section
variable {C : Type u₁} [Category.{u₁, 0} C] {D : Type u₂} [Category.{u₂, 0} D]

-- #region one_side
/-- Treat one single type in a special way: before a function on `Bool`, negate. -/
noncomputable def twist (A : Type) : A → A :=
  open Classical in if h : A = Bool then fun a => cast h.symm (!(cast h a)) else fun a => a

theorem twist_bool (b : Bool) : twist Bool b = !b := by simp [twist]

/-- Put `twist` in front. -/
noncomputable def twisted (A B : Type) (h : (homProf Type).at A B) : (homProf Type).at A B :=
  fun a => h (twist A a)

theorem twisted_right :
    SquareRight (C := Type) (D := Type) (homProf Type) (homProf Type) twisted := by
  sorry

theorem twisted_not_left :
    ¬ SquareLeft (C := Type) (D := Type) (homProf Type) (homProf Type) twisted := by
  sorry
-- #endregion

-- #region adjunction
/-- The translation of an adjunction `L ⊣ R` is a natural transformation between profunctors. -/
def translate {L : Functor C D} {R : Functor D C} (H : HomAdjunction L R) :
    NatTrans (arrowsFrom L) (arrowsInto R) :=
  ofPair (fun _ _ h => H.φ h) (by
    intro c c' d d' f g (h : L.obj c ⟶ d)
    show H.φ (g ⊚ h ⊚ L.map f) = R.map g ⊚ H.φ h ⊚ f
    sorry)

/-- Two transformations that undo each other are an adjunction. -/
def adjunctionOf {L : Functor C D} {R : Functor D C}
    (α : NatTrans (arrowsFrom L) (arrowsInto R)) (β : NatTrans (arrowsInto R) (arrowsFrom L))
    (βα : ∀ (c : C) (d : D) (h : L.obj c ⟶ d), β.app (⟨c⟩, d) (α.app (⟨c⟩, d) h) = h)
    (αβ : ∀ (c : C) (d : D) (k : c ⟶ R.obj d), α.app (⟨c⟩, d) (β.app (⟨c⟩, d) k) = k) :
    HomAdjunction L R where
  φ {c d} h := α.app (⟨c⟩, d) h
  ψ {c d} k := β.app (⟨c⟩, d) k
  ψ_φ h := βα _ _ h
  φ_ψ k := αβ _ _ k
  target {c d d'} g h := by
    -- the square for the pair (identity, g)
    have sq : α.app (⟨c⟩, d') (g ⊚ h ⊚ L.map (𝟙 c)) = R.map g ⊚ α.app (⟨c⟩, d) h ⊚ 𝟙 c :=
      pair_of_nat α (𝟙 c) g h
    sorry
  source {c c' d} h f := by
    sorry
-- #endregion

-- #region diagonal
/-- A natural transformation from the arrows to `P` picks one reason at every pair `(c, c)`. -/
def atIdentity {P : ProfBetween C C} (α : NatTrans (homProf C) P) (c : C) : P.at c c :=
  α.app (⟨c⟩, c) (𝟙 c)

/-- The reasons it picks fit together: changing the right end of one is changing the left end of the other. -/
theorem atIdentity_fits {P : ProfBetween C C} (α : NatTrans (homProf C) P) {c c' : C} (f : c ⟶ c') :
    P.rmap f (atIdentity α c) = P.lmap f (atIdentity α c') := by
  sorry

/-- One reason at every pair `(c, c)`, fitting together, is enough for a natural transformation. -/
def fromDiagonal {P : ProfBetween C C} (e : (c : C) → P.at c c)
    (fits : ∀ {c c' : C} (f : c ⟶ c'), P.rmap f (e c) = P.lmap f (e c')) : NatTrans (homProf C) P :=
  ofPair (fun c _ h => P.rmap h (e c)) (by
    intro c c' d d' f g (h : c ⟶ d)
    show P.rmap (g ⊚ h ⊚ f) (e c') = P.dimap f g (P.rmap h (e c))
    sorry)
-- #endregion

end

end Cats.III.L6_1.Exercises
