/-
Lecture II 5.1: SOLUTIONS.
-/
import Cats.II.L5_1.Defs
namespace Cats.II.L5_1.Solutions
open Cats Cats.II.L5_1 Cats.I.L2_1

universe u
variable {C : Type u} [Category.{u, 0} C]

/-! ### Fully faithful -/

-- #region yo_faithful
/-- The embedding never merges two arrows. -/
theorem yo_faithful {a b : C} (f g : a ⟶ b) (h : (yo C).map f = (yo C).map g) : f = g := by
  have at_id : f ⊚ 𝟙 a = g ⊚ 𝟙 a := congrFun (congrArg (fun φ => φ.app ⟨a⟩) h) (𝟙 a)
  rw [Category.comp_id, Category.comp_id] at at_id
  exact at_id
-- #endregion

-- #region yo_full
/-- Every natural transformation between hom-functors comes from an arrow. -/
theorem yo_full {a b : C} (φ : NatTrans (homTo a) (homTo b)) :
    ∃ f : a ⟶ b, (yo C).map f = φ := by
  refine ⟨φ.app ⟨a⟩ (𝟙 a), ?_⟩
  apply NatTrans.ext
  intro x
  funext h
  exact (is_composition φ h).symm
-- #endregion

-- #region coyo_full
/-- The other embedding is full too. Look at the ends of `f`. -/
theorem coyo_full {a b : C} (φ : NatTrans (homFrom a) (homFrom b)) :
    ∃ f : b ⟶ a, ∀ (x : C) (h : a ⟶ x), φ.app x h = h ⊚ f := by
  refine ⟨φ.app a (𝟙 a), ?_⟩
  intro x h
  have sq : h ⊚ φ.app a (𝟙 a) = φ.app x (h ⊚ 𝟙 a) := congrFun (φ.naturality h) (𝟙 a)
  rw [Category.comp_id] at sq
  exact sq.symm
-- #endregion

/-! ### Isomorphic objects -/

-- #region iso_gives
/-- The easy direction: an isomorphism `f` matches the arrows into `a` with those into `b`. -/
theorem iso_gives {a b : C} (f : a ⟶ b) (iso : IsIso f) (x : C) :
    IsIso (Obj := Type) (A := x ⟶ a) (B := x ⟶ b) (fun h => f ⊚ h) := by
  obtain ⟨g, gf, fg⟩ := iso
  refine ⟨fun k => g ⊚ k, ?_, ?_⟩
  · funext h
    show g ⊚ (f ⊚ h) = h
    rw [← Category.assoc, gf, Category.id_comp]
  · funext k
    show f ⊚ (g ⊚ k) = k
    rw [← Category.assoc, fg, Category.id_comp]
-- #endregion

/-! ### Orders -/

-- #region up_sets
/-- The same with everything above. Which one is contained in which? -/
theorem le_iff_above {P : Type u} (le : P → P → Prop) (refl : ∀ a, le a a)
    (trans : ∀ a b c, le a b → le b c → le a c) (a b : P) :
    le a b ↔ ∀ x, le b x → le a x :=
  ⟨fun hab x hbx => trans a b x hab hbx, fun all => all b (refl b)⟩
-- #endregion

-- #region gcd_assoc
/-- Two numbers with the same divisors are equal: antisymmetry, after asking twice. -/
theorem eq_of_same_divisors {m n : Nat} (h : ∀ x, x ∣ m ↔ x ∣ n) : m = n :=
  Nat.dvd_antisymm ((h m).mp (Nat.dvd_refl m)) ((h n).mpr (Nat.dvd_refl n))

/-- So `gcd` is associative, because "and" is. -/
theorem gcd_assoc (a b c : Nat) : Nat.gcd (Nat.gcd a b) c = Nat.gcd a (Nat.gcd b c) := by
  apply eq_of_same_divisors
  intro x
  rw [Nat.dvd_gcd_iff, Nat.dvd_gcd_iff, Nat.dvd_gcd_iff, Nat.dvd_gcd_iff]
  exact and_assoc
-- #endregion

/-! ### Monoids and programs -/

-- #region cayley
/-- A function on a monoid that commutes with multiplication on the right is multiplication on
    the left, by its value at `one`. -/
theorem cayley {M : Type} (mul : M → M → M) (one : M) (one_mul : ∀ x, mul one x = x)
    (φ : M → M) (natural : ∀ h k, φ (mul h k) = mul (φ h) k) :
    ∀ h, φ h = mul (φ one) h := by
  intro h
  calc φ h = φ (mul one h)    := by rw [one_mul]
    _ = mul (φ one) h         := natural one h
-- #endregion

-- #region dlist_laws
theorem toList_of {A : Type} (xs : List A) : (DList.of xs).toList = xs :=
  List.append_nil xs

/-- Appending lists becomes composing functions. -/
theorem of_append {A : Type} (xs ys : List A) :
    DList.of (xs ++ ys) = (DList.of xs).append (DList.of ys) := by
  funext rest
  exact List.append_assoc xs ys rest
-- #endregion

-- #region round_trips
/-- Out and in again gives the same function, without any assumption. -/
theorem toY_fromY {A B : Type} (btoa : B → A) : toY (fromY btoa) = btoa := rfl

/-- The other round trip needs naturality. -/
theorem fromY_toY {A B : Type} (poly : {X : Type} → (A → X) → (B → X))
    (natural : ∀ {X Y : Type} (g : X → Y) (k : A → X), g ∘ poly k = poly (g ∘ k))
    {X : Type} (k : A → X) : fromY (toY poly) k = poly k :=
  natural k id
-- #endregion

/-! ### The lemma is natural -/

-- #region lemma_natural
/-- Natural in `F`: apply `Φ` before or after reading off. -/
theorem natural_in_F {a : C} {F G : Functor C Type} (Φ : NatTrans F G)
    (φ : NatTrans (homFrom a) F) : element (Φ.vcomp φ) = Φ.app a (element φ) := rfl

/-- Natural in `a`: move along `f` before or after reading off. -/
theorem natural_in_a {a b : C} {F : Functor C Type} (f : a ⟶ b)
    (φ : NatTrans (homFrom a) F) :
    element (φ.vcomp ((coyo C).map (A := ⟨b⟩) (B := ⟨a⟩) f)) = F.map f (element φ) := by
  have sq := congrFun (φ.naturality f) (𝟙 a)
  calc φ.app b (𝟙 b ⊚ f)
      = φ.app b (f ⊚ 𝟙 a)        := by rw [Category.id_comp, Category.comp_id]
    _ = F.map f (φ.app a (𝟙 a))  := sq.symm
-- #endregion

end Cats.II.L5_1.Solutions
