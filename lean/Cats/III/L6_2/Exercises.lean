/-
Lecture III 6.2: EXERCISES. Replace each `sorry` with a proof or a definition.

Open the `lean/` folder in VS Code (with the Lean 4 extension), or run `lake build` in it.
A finished exercise makes the "declaration uses `sorry`" warning disappear.

For a profunctor `P : Prof C` (from `Cats/End.lean`):
  `P.at a b`                 the set at the pair (a, b)
  `P.rmap f`, `P.lmap f`     for `f : a ⟶ b`: from `P.at a a` and from `P.at b b` to `P.at a b`
  `End P`                    pairs `⟨x, fits⟩` with `fits f : P.rmap f (x a) = P.lmap f (x b)`
  `DinatTrans P Q`           fields `app` and `dinatural`
From `Cats.III.L6_2.Defs`:
  `dimap_id P r`             `P.dimap (𝟙 _) (𝟙 _) r = r`
  `dimap_comp P f f' g g' r` `P.dimap f' g' (P.dimap f g r) = P.dimap (f ⊚ f') (g' ⊚ g) r`
  `rmap_lmap P f g r`, `lmap_rmap P f g r`   both orders of the halves are `P.dimap f g r`
`P.rmap f` is short for `P.dimap (𝟙 _) f`, and `P.lmap f` for `P.dimap f (𝟙 _)`.
-/
import Cats.III.L6_2.Defs
namespace Cats.III.L6_2.Exercises
open Cats Cats.III.L6_2

universe u

variable {C : Type u} [Category.{u, 0} C]

-- #region fit_comp
/-- For an identity, the wedge condition always holds. -/
theorem fit_id (P : Prof C) {a : C} (x : P.at a a) : P.rmap (𝟙 a) x = P.lmap (𝟙 a) x := sorry

/-- If the condition holds for `f` and for `g`, it holds for their composite. -/
theorem fit_comp (P : Prof C) {a b c : C} (f : a ⟶ b) (g : b ⟶ c)
    (x : P.at a a) (y : P.at b b) (z : P.at c c)
    (hf : P.rmap f x = P.lmap f y) (hg : P.rmap g y = P.lmap g z) :
    P.rmap (g ⊚ f) x = P.lmap (g ⊚ f) z := by
  sorry
-- #endregion

-- #region carry
/-- Along an isomorphism `f` with inverse `g`, "fits" means "carried from one to the other". -/
theorem carry (P : Prof C) {a b : C} (f : a ⟶ b) (g : b ⟶ a) (gf : g ⊚ f = 𝟙 a) (fg : f ⊚ g = 𝟙 b)
    (x : P.at a a) (y : P.at b b) : P.rmap f x = P.lmap f y ↔ P.dimap g f x = y := by
  sorry
-- #endregion

-- #region constant
/-- In an end over a constant profunctor, an arrow forces two entries to be equal. -/
theorem const_same {S : Type} (x : End (constProf C S)) {a b : C} (f : a ⟶ b) :
    x.1 a = x.1 b := sorry

/-- An object with an arrow to every other one: then one value decides the whole family. -/
theorem const_end {S : Type} (o : C) (out : (a : C) → (o ⟶ a)) (x : End (constProf C S)) :
    x = ⟨fun _ => x.1 o, fun _ => rfl⟩ := by
  sorry
-- #endregion

-- #region limit_end
/-- The compatible families of a diagram `D`, as in II 1.2. -/
def Families (D : Functor C Type) : Type u :=
  { x : (a : C) → D.obj a // ∀ {a b : C} (f : a ⟶ b), D.map f (x a) = x b }

/-- Every limit in `Type` is an end. -/
def familyToEnd (D : Functor C Type) (x : Families D) : End (ofFunctor D) :=
  ⟨x.1, fun {a b} f => sorry⟩

def endToFamily (D : Functor C Type) (x : End (ofFunctor D)) : Families D :=
  ⟨x.1, fun {a b} f => sorry⟩
-- #endregion

-- #region nothing
/-- No element of every type. -/
theorem nothing (x : (A : Type) → A) : False := sorry

/-- And no way to find a fixed point of every function. -/
theorem no_fix (x : (A : Type) → (A → A) → A) : False := sorry
-- #endregion

-- #region or_not
open Classical in
/-- With a classical axiom, there is a decision for each type: the product has an element. -/
noncomputable def decideAll : (A : Type) → orNot.at A A := fun A =>
  if h : Nonempty A then .inl (Classical.choice h) else .inr fun a => (h ⟨a⟩).elim

/-- But no family of decisions fits together: the end is empty. -/
theorem no_uniform_decision (x : End orNot) : False := by
  sorry
-- #endregion

-- #region filter
/-- The equation of the exercise `filter` in I 9.1, with the two identities that the lifting adds. -/
theorem filter_slide {A B : Type} (f : A → B) (p : B → Bool) (xs : List A) :
    ((xs.map fun a => a).filter fun a => p (f a)).map f = ((xs.map f).filter p).map fun b => b := by
  sorry

/-- `filter` is dinatural, from tests to functions on lists. -/
def filterD : DinatTrans tests onLists where
  app _ p := fun xs => xs.filter p
  dinatural f p := sorry
-- #endregion

-- #region times
/-- Apply `h` to `x`, `n` times. -/
def iter {A : Type} (h : A → A) : Nat → A → A
  | 0,     x => x
  | n + 1, x => h (iter h n x)

/-- Walking `f` first and going round `B`, or going round `A` and walking `f` last. -/
theorem iter_slide {A B : Type} (f : A → B) (h : B → A) (n : Nat) (x : A) :
    f (iter (fun a => h (f a)) n x) = iter (fun b => f (h b)) n (f x) := by
  sorry

def times (n : Nat) : DinatTrans (homProf Type) (homProf Type) where
  app _ h := iter h n
  dinatural f h := sorry
-- #endregion

-- #region nat_after
/-- First dinatural, then natural: the composite is dinatural. -/
def natAfter {P Q R : Prof C} (β : NatTrans Q R) (α : DinatTrans P Q) : DinatTrans P R where
  app a r := β.app (⟨a⟩, a) (α.app a r)
  dinatural {a b} f r := by
    have sq : Cats.III.L6_1.SquarePair Q R (fun c d => β.app (⟨c⟩, d)) := Cats.III.L6_1.pair_of_nat β
    sorry

/-- So a natural transformation carries the end of `P` to the end of `Q`. -/
def endMap {P Q : Prof C} (β : NatTrans P Q) (x : End P) : End Q :=
  ⟨fun a => β.app (⟨a⟩, a) (x.1 a), fun {a b} f => by
    have sq : Cats.III.L6_1.SquarePair P Q (fun c d => β.app (⟨c⟩, d)) := Cats.III.L6_1.pair_of_nat β
    sorry⟩
-- #endregion

-- #region dinat_end
/-- Dinatural transformations are themselves the elements of an end. -/
def dinatToEnd {P Q : Prof C} (α : DinatTrans P Q) : End (between P Q) :=
  ⟨α.app, fun {a b} f => funext fun (r : P.at b a) => by
    show Q.dimap (𝟙 a) f (α.app a (P.dimap f (𝟙 a) r)) = Q.dimap f (𝟙 b) (α.app b (P.dimap (𝟙 b) f r))
    sorry⟩

def endToDinat {P Q : Prof C} (x : End (between P Q)) : DinatTrans P Q where
  app := x.1
  dinatural f r := sorry
-- #endregion

-- #region fixed_points
/-- The points that a function leaves where they are. -/
def Fix {A : Type} (k : A → A) : Type := { x : A // k x = x }

/-- For `f : A → B` and `h : B → A`: the two round trips have equally many fixed points. -/
def across {A B : Type} (f : A → B) (h : B → A) (x : Fix fun a => h (f a)) : Fix fun b => f (h b) :=
  ⟨f x.1, sorry⟩

theorem across_back {A B : Type} (f : A → B) (h : B → A) (x : Fix fun a => h (f a)) :
    across h f (across f h x) = x := sorry
-- #endregion

-- #region nat_end
/-- The other half of the exercise "One reason at every point of the diagonal" in 6.1. -/
def fromHom {P : Prof C} (α : NatTrans (homProf C) P) : End P :=
  ⟨fun a => α.app (⟨a⟩, a) (𝟙 a), fun {a b} f => by
    have right : α.app (⟨a⟩, b) (f ⊚ 𝟙 a ⊚ 𝟙 a) = P.dimap (𝟙 a) f (α.app (⟨a⟩, a) (𝟙 a)) :=
      Cats.III.L6_1.pair_of_nat α (𝟙 a) f (𝟙 a)
    have left : α.app (⟨a⟩, b) (𝟙 b ⊚ 𝟙 b ⊚ f) = P.dimap f (𝟙 b) (α.app (⟨b⟩, b) (𝟙 b)) :=
      Cats.III.L6_1.pair_of_nat α f (𝟙 b) (𝟙 b)
    simp only [Category.comp_id] at right
    simp only [Category.id_comp] at left
    exact right.symm.trans left⟩

/-- An element of the end sends every arrow to an element of `P`. The calculation is that of `fromDiagonal` in 6.1. -/
def toHom {P : Prof C} (x : End P) : NatTrans (homProf C) P :=
  Cats.III.L6_1.ofPair (P := homProf C) (fun a _ h => P.rmap h (x.1 a)) (by
    intro a a' b b' f g (h : a ⟶ b)
    show P.dimap (𝟙 a') (g ⊚ h ⊚ f) (x.1 a') = P.dimap f g (P.dimap (𝟙 a) h (x.1 a))
    have fit : P.dimap (𝟙 a') f (x.1 a') = P.dimap f (𝟙 a) (x.1 a) := x.2 f
    calc P.dimap (𝟙 a') (g ⊚ h ⊚ f) (x.1 a')
        = P.dimap (𝟙 a') (g ⊚ h) (P.dimap (𝟙 a') f (x.1 a')) := by
            rw [dimap_comp, Category.comp_id, Category.assoc]
      _ = P.dimap (𝟙 a') (g ⊚ h) (P.dimap f (𝟙 a) (x.1 a)) := by rw [fit]
      _ = P.dimap f g (P.dimap (𝟙 a) h (x.1 a)) := by
            rw [dimap_comp, dimap_comp, Category.comp_id, Category.comp_id, Category.id_comp])

/-- There and back: we get the same element of the end. -/
theorem fromHom_toHom {P : Prof C} (x : End P) : fromHom (toHom x) = x := by
  sorry
-- #endregion

end Cats.III.L6_2.Exercises
