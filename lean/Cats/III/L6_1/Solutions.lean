/-
Lecture III 6.1: SOLUTIONS.

For a profunctor `P : ProfBetween C D`:
  `P.at c d`                 the set of reasons at the pair (c, d)
  `P.dimap f g r`            lift `f : c' ⟶ c` and `g : d ⟶ d'`, and apply the result to `r : P.at c d`
  `P.lmap f r`, `P.rmap g r` the same with an identity in the other place
  `P.dimap_id r`             `P.dimap (𝟙 _) (𝟙 _) r = r`
  `P.dimap_comp f f' g g' r` `P.dimap f' g' (P.dimap f g r) = P.dimap (f ⊚ f') (g' ⊚ g) r`
  `P.rmap_lmap f g r`, `P.lmap_rmap f g r`   both orders of the halves are `P.dimap f g r`
-/
import Cats.III.L6_1.Defs
namespace Cats.III.L6_1.Solutions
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
  intro X t
  induction t with
  | nil => exact ⟨0, [], fun i => i.elim0, rfl⟩
  | cons a t ih =>
    obtain ⟨n, (s : List (Fin n)), x, (h : s.map x = t)⟩ := ih
    -- one more place: number 0 holds `a`, and the old places move up by one
    refine ⟨n + 1, 0 :: s.map Fin.succ, fun i => Fin.cases a x i, ?_⟩
    show a :: (s.map Fin.succ).map (fun i => Fin.cases a x i) = a :: t
    rw [List.map_map, ← h]
    rfl
-- #endregion

-- #region containers
/-- Finitely many positions in every shape are enough. -/
theorem shape_finitary {S : Type} {P : S → Type}
    (few : ∀ s, ∃ (n : Nat) (e : Fin n → P s), Surjective e) : Finitary (shape S P) := by
  rintro X ⟨s, k⟩
  obtain ⟨n, e, hit⟩ := few s
  -- position `p` has the number `Classical.choose (hit p)`
  refine ⟨n, ⟨s, fun p => Classical.choose (hit p)⟩, fun i => k (e i), ?_⟩
  show (⟨s, fun p => k (e (Classical.choose (hit p)))⟩ : (s : S) × (P s → X)) = ⟨s, k⟩
  congr
  funext p
  rw [Classical.choose_spec (hit p)]

/-- And they are necessary. Look at the container in which every position holds itself. -/
theorem positions_finite {S : Type} {P : S → Type} (fin : Finitary (shape S P)) (s : S) :
    ∃ (n : Nat) (e : Fin n → P s), Surjective e := by
  obtain ⟨n, ⟨s', k⟩, x, h⟩ := fin (P s) ⟨s, fun p => p⟩
  have same : (⟨s', fun p => x (k p)⟩ : (s' : S) × (P s' → P s)) = ⟨s, fun p => p⟩ := h
  cases same_shape : (congrArg Sigma.fst same : s' = s)
  have all : (fun p => x (k p)) = fun p => p := eq_of_heq (Sigma.mk.inj same).2
  exact ⟨n, x, fun p => ⟨k p, congrFun all p⟩⟩
-- #endregion

/-! ### Relations and reasons -/

section
variable {C : Type u₁} [Category.{u₁, v₁} C] {D : Type u₂} [Category.{u₂, v₂} D]

-- #region round_trip
/-- From a relation to a profunctor and back: nothing is lost. -/
theorem relation_back (R : C → D → Prop) (h : Closed R) (c : C) (d : D) :
    Related (ofRelation R h) c d ↔ R c d :=
  ⟨fun ⟨r⟩ => r.down, fun r => ⟨⟨r⟩⟩⟩

/-- From a profunctor to a relation and back: every reason becomes "because it is so". -/
def forgetReason (P : ProfBetween C D) : NatTrans P (ofRelation (Related P) (related_closed P)) where
  app _ := fun r => ⟨⟨r⟩⟩
  naturality _ := rfl

/-- Nothing is lost here either, if there was never more than one reason. -/
theorem forget_injective (P : ProfBetween C D) (one : ∀ c d (r r' : P.at c d), r = r')
    (c : C) (d : D) : Cats.I.L2_1.Injective ((forgetReason P).app (⟨c⟩, d)) :=
  fun r r' _ => one c d r r'
-- #endregion

-- #region same_number
/-- Go along `g` and come back along its inverse: every reason is the old one again. -/
theorem there_and_back (P : ProfBetween C D) {c : C} {d d' : D} (g : d ⟶ d') (g' : d' ⟶ d)
    (h : g' ⊚ g = 𝟙 d) (r : P.at c d) : P.rmap g' (P.rmap g r) = r := by
  unfold ProfBetween.rmap
  rw [P.dimap_comp, h, Category.comp_id, P.dimap_id]
-- #endregion

-- #region fix_left
/-- Hold the key still. What is left is a functor on `D`. -/
def fixLeft (P : ProfBetween C D) (c : C) : Functor D Type where
  obj d := P.at c d
  map g := P.rmap g
  map_id d := by funext r; exact P.dimap_id r
  map_comp g' g := by
    funext r
    show P.dimap (𝟙 c) (g' ⊚ g) r = P.dimap (𝟙 c) g' (P.dimap (𝟙 c) g r)
    rw [P.dimap_comp, Category.comp_id]

/-- A functor on `D` as a profunctor that does not look at the key. -/
def ignoreLeft (F : Functor D Type) : ProfBetween C D where
  obj x := F.obj x.2
  map φ := F.map φ.2
  map_id x := F.map_id x.2
  map_comp ψ φ := F.map_comp ψ.2 φ.2
-- #endregion

end

/-! ### In a program -/

-- #region lawful
instance : LawfulDimap Partial where
  dimap_id r := by
    funext a
    show (r a).map (fun b => b) = r a
    cases r a <;> rfl
  dimap_comp f f' g g' r := by
    funext a
    show ((r (f (f' a))).map g).map g' = (r (f (f' a))).map (fun b => g' (g b))
    cases r (f (f' a)) <;> rfl

/-- A function that counts how often it has been adapted. -/
def Counted (A B : Type) : Type := (A → B) × Nat

instance : HasDimap Counted where
  dimap f g r := (fun a' => g (r.1 (f a')), r.2 + 1)

/-- The type of `dimap` is right, and still this is no profunctor. -/
theorem counted_not_lawful : ¬ LawfulDimap Counted := by
  intro h
  have e := h.dimap_id ((fun n => n, 0) : Counted Nat Nat)
  have : 0 + 1 = 0 := congrArg Prod.snd e
  contradiction
-- #endregion

/-! ### Natural transformations between profunctors -/

section
variable {C : Type u₁} [Category.{u₁, 0} C] {D : Type u₂} [Category.{u₂, 0} D]

-- #region one_side
/-- Treat one single type in a special way: before a function on `Bool`, negate. -/
noncomputable def twist (A : Type) : A → A :=
  open Classical in if h : A = Bool then fun a => cast h.symm (!(cast h a)) else fun a => a

theorem twist_bool (b : Bool) : twist Bool b = !b := by simp [twist]

theorem unit_ne_bool : Unit ≠ Bool := by
  intro h
  have one : ∀ x y : Unit, x = y := fun _ _ => rfl
  rw [h] at one
  exact absurd (one true false) (by decide)

/-- Put `twist` in front. -/
noncomputable def twisted (A B : Type) (h : (homProf Type).at A B) : (homProf Type).at A B :=
  fun a => h (twist A a)

theorem twisted_right :
    SquareRight (C := Type) (D := Type) (homProf Type) (homProf Type) twisted :=
  fun _ _ => rfl

theorem twisted_not_left :
    ¬ SquareLeft (C := Type) (D := Type) (homProf Type) (homProf Type) twisted := by
  intro sq
  -- `f : Unit → Bool` always answers true, and `h` is the identity on `Bool`
  have e := congrFun (sq (c := Bool) (c' := Unit) (d := Bool) (fun _ => true) (fun b => b)) ()
  have : true = twist Bool true := e
  rw [twist_bool] at this
  contradiction
-- #endregion

-- #region adjunction
/-- The translation of an adjunction `L ⊣ R` is a natural transformation between profunctors. -/
def translate {L : Functor C D} {R : Functor D C} (H : HomAdjunction L R) :
    NatTrans (arrowsFrom L) (arrowsInto R) :=
  ofPair (fun _ _ h => H.φ h) (by
    intro c c' d d' f g (h : L.obj c ⟶ d)
    show H.φ (g ⊚ h ⊚ L.map f) = R.map g ⊚ H.φ h ⊚ f
    rw [H.target, H.source])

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
    rw [L.map_id, Category.comp_id] at sq
    exact sq.trans (congrArg (R.map g ⊚ ·) (Category.comp_id (Obj := C) _))
  source {c c' d} h f := by
    -- the square for the pair (f, identity)
    have sq : α.app (⟨c'⟩, d) (𝟙 d ⊚ h ⊚ L.map f) = R.map (𝟙 d) ⊚ α.app (⟨c⟩, d) h ⊚ f :=
      pair_of_nat α f (𝟙 d) h
    rw [Category.id_comp] at sq
    exact sq.trans ((congrArg (· ⊚ _) (R.map_id d)).trans (Category.id_comp (Obj := C) _))
-- #endregion

-- #region diagonal
/-- A natural transformation from the arrows to `P` picks one reason at every pair `(c, c)`. -/
def atIdentity {P : ProfBetween C C} (α : NatTrans (homProf C) P) (c : C) : P.at c c :=
  α.app (⟨c⟩, c) (𝟙 c)

/-- The reasons it picks fit together: changing the right end of one is changing the left end of the other. -/
theorem atIdentity_fits {P : ProfBetween C C} (α : NatTrans (homProf C) P) {c c' : C} (f : c ⟶ c') :
    P.rmap f (atIdentity α c) = P.lmap f (atIdentity α c') := by
  have right : α.app (⟨c⟩, c') (f ⊚ 𝟙 c ⊚ 𝟙 c) = P.dimap (𝟙 c) f (α.app (⟨c⟩, c) (𝟙 c)) :=
    pair_of_nat α (𝟙 c) f (𝟙 c)
  have left : α.app (⟨c⟩, c') (𝟙 c' ⊚ 𝟙 c' ⊚ f) = P.dimap f (𝟙 c') (α.app (⟨c'⟩, c') (𝟙 c')) :=
    pair_of_nat α f (𝟙 c') (𝟙 c')
  simp only [Category.comp_id] at right
  simp only [Category.id_comp] at left
  exact right.symm.trans left

/-- One reason at every pair `(c, c)`, fitting together, is enough for a natural transformation. -/
def fromDiagonal {P : ProfBetween C C} (e : (c : C) → P.at c c)
    (fits : ∀ {c c' : C} (f : c ⟶ c'), P.rmap f (e c) = P.lmap f (e c')) : NatTrans (homProf C) P :=
  ofPair (fun c _ h => P.rmap h (e c)) (by
    intro c c' d d' f g (h : c ⟶ d)
    show P.rmap (g ⊚ h ⊚ f) (e c') = P.dimap f g (P.rmap h (e c))
    have fit : P.dimap (𝟙 c') f (e c') = P.dimap f (𝟙 c) (e c) := fits f
    calc P.dimap (𝟙 c') (g ⊚ h ⊚ f) (e c')
        = P.dimap (𝟙 c') (g ⊚ h) (P.dimap (𝟙 c') f (e c')) := by
            rw [P.dimap_comp, Category.comp_id, Category.assoc]
      _ = P.dimap (𝟙 c') (g ⊚ h) (P.dimap f (𝟙 c) (e c)) := by rw [fit]
      _ = P.dimap f g (P.dimap (𝟙 c) h (e c)) := by
            rw [P.dimap_comp, P.dimap_comp, Category.comp_id, Category.comp_id, Category.id_comp])

/-- The transformation is determined by its reasons on the diagonal. -/
theorem fromDiagonal_atIdentity {P : ProfBetween C C} (α : NatTrans (homProf C) P) :
    fromDiagonal (atIdentity α) (atIdentity_fits α) = α := by
  apply NatTrans.ext
  rintro ⟨⟨c⟩, d⟩
  funext (h : c ⟶ d)
  have sq : α.app (⟨c⟩, d) (h ⊚ 𝟙 c ⊚ 𝟙 c) = P.dimap (𝟙 c) h (α.app (⟨c⟩, c) (𝟙 c)) :=
    pair_of_nat α (𝟙 c) h (𝟙 c)
  simp only [Category.comp_id] at sq
  exact sq.symm
-- #endregion

end

end Cats.III.L6_1.Solutions
