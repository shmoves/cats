/-
Lecture II 5.1: SOLUTIONS.
-/
import Cats.II.L5_1.Defs
namespace Cats.II.L5_1.Solutions
open Cats Cats.II.L5_1 Cats.I.L2_1 Cats.II.L4_2

universe u
variable {C : Type u} [Category.{u, 0} C]

/-! ### Fully faithful -/

-- #region yo_faithful
/-- The embedding never merges two arrows. -/
theorem yo_faithful {a b : C} (f g : a ⟶ b) (h : (yo C).map f = (yo C).map g) : f = g := by
  have at_id : f ⊚ 𝟙 a = g ⊚ 𝟙 a := congrFun (congrArg (fun α => α.app ⟨a⟩) h) (𝟙 a)
  rw [Category.comp_id, Category.comp_id] at at_id
  exact at_id
-- #endregion

-- #region yo_full
/-- Every natural transformation between hom-functors comes from an arrow. -/
theorem yo_full {a b : C} (α : NatTrans (homTo a) (homTo b)) :
    ∃ f : a ⟶ b, (yo C).map f = α := by
  refine ⟨phiTo α, ?_⟩
  apply NatTrans.ext
  intro x
  funext h
  exact (is_composition α h).symm
-- #endregion

-- #region coyo_full
/-- The other embedding is full too. Look at the ends of `f`. -/
theorem coyo_full {a b : C} (α : NatTrans (homFrom a) (homFrom b)) :
    ∃ f : b ⟶ a, ∀ (x : C) (h : a ⟶ x), α.app x h = h ⊚ f := by
  refine ⟨α.app a (𝟙 a), ?_⟩
  intro x h
  have sq : h ⊚ α.app a (𝟙 a) = α.app x (h ⊚ 𝟙 a) := congrFun (α.naturality h) (𝟙 a)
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
    (α : M → M) (natural : ∀ h k, α (mul h k) = mul (α h) k) :
    ∀ h, α h = mul (α one) h := by
  intro h
  calc α h = α (mul one h)    := by rw [one_mul]
    _ = mul (α one) h         := natural one h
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
/-- Change the functor along `Φ` and the object along `f`, both at once. -/
theorem natural_in_both {a b : C} {F G : Functor C Type} (Φ : NatTrans F G) (f : a ⟶ b)
    (α : NatTrans (homFrom a) F) :
    phi ((Φ.vcomp α).vcomp ((coyo C).map (A := ⟨b⟩) (B := ⟨a⟩) f)) = G.map f (Φ.app a (phi α)) := by
  calc Φ.app b (α.app b (𝟙 b ⊚ f))
      = Φ.app b (α.app b (f ⊚ 𝟙 a))    := by rw [Category.id_comp, Category.comp_id]
    _ = G.map f (Φ.app a (α.app a (𝟙 a))) := (congrFun ((Φ.vcomp α).naturality f) (𝟙 a)).symm
-- #endregion

end Cats.II.L5_1.Solutions
