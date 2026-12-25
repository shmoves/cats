/-
Lecture II 5.1: EXERCISES. Replace each `sorry` with a proof.

`yo C` sends an object `a` to `homTo a` and an arrow `f` to the family `f ⊚ -`.
  `φ.app ⟨x⟩`          the component at `x`. The brackets `⟨x⟩` make an object of `Op C` out of `x`
  `is_composition φ h`  the lemma: `φ.app ⟨x⟩ h = φ.app ⟨a⟩ (𝟙 a) ⊚ h`
  `NatTrans.ext h`     proves `φ = ψ` from `h : ∀ x, φ.app x = ψ.app x`
  `φ.naturality k`     an equation between functions; `congrFun` applies it to one element

Useful: `rw [h]`, `funext x`, `h₁.trans h₂`, `h.symm`, `obtain ⟨f, hf⟩ := h`, and
`show t`, which restates the goal as `t` if both compute to the same thing.
-/
import Cats.II.L5_1.Defs
namespace Cats.II.L5_1.Exercises
open Cats Cats.II.L5_1 Cats.I.L2_1

universe u
variable {C : Type u} [Category.{u, 0} C]

/-! ### Fully faithful -/

-- #region yo_faithful
/-- The embedding never merges two arrows. -/
theorem yo_faithful {a b : C} (f g : a ⟶ b) (h : (yo C).map f = (yo C).map g) : f = g := sorry
-- #endregion

-- #region yo_full
/-- Every natural transformation between hom-functors comes from an arrow. -/
theorem yo_full {a b : C} (φ : NatTrans (homTo a) (homTo b)) :
    ∃ f : a ⟶ b, (yo C).map f = φ := sorry
-- #endregion

-- #region coyo_full
/-- The other embedding is full too. Look at the ends of `f`. -/
theorem coyo_full {a b : C} (φ : NatTrans (homFrom a) (homFrom b)) :
    ∃ f : b ⟶ a, ∀ (x : C) (h : a ⟶ x), φ.app x h = h ⊚ f := sorry
-- #endregion

/-! ### Isomorphic objects -/

-- #region iso_gives
/-- The easy direction: an isomorphism `f` matches the arrows into `a` with those into `b`. -/
theorem iso_gives {a b : C} (f : a ⟶ b) (iso : IsIso f) (x : C) :
    IsIso (Obj := Type) (A := x ⟶ a) (B := x ⟶ b) (fun h => f ⊚ h) := sorry
-- #endregion

/-! ### Orders -/

-- #region up_sets
/-- The same with everything above. Which one is contained in which? -/
theorem le_iff_above {P : Type u} (le : P → P → Prop) (refl : ∀ a, le a a)
    (trans : ∀ a b c, le a b → le b c → le a c) (a b : P) :
    le a b ↔ ∀ x, le b x → le a x := sorry
-- #endregion

-- #region gcd_assoc
/-- Two numbers with the same divisors are equal: antisymmetry, after asking twice. -/
theorem eq_of_same_divisors {m n : Nat} (h : ∀ x, x ∣ m ↔ x ∣ n) : m = n := sorry

/-- So `gcd` is associative, because "and" is. -/
theorem gcd_assoc (a b c : Nat) : Nat.gcd (Nat.gcd a b) c = Nat.gcd a (Nat.gcd b c) := sorry
-- #endregion

/-! ### Monoids and programs -/

-- #region cayley
/-- A function on a monoid that commutes with multiplication on the right is multiplication on
    the left, by its value at `one`. -/
theorem cayley {M : Type} (mul : M → M → M) (one : M) (one_mul : ∀ x, mul one x = x)
    (φ : M → M) (natural : ∀ h k, φ (mul h k) = mul (φ h) k) :
    ∀ h, φ h = mul (φ one) h := sorry
-- #endregion

-- #region dlist_laws
theorem toList_of {A : Type} (xs : List A) : (DList.of xs).toList = xs := sorry

/-- Appending lists becomes composing functions. -/
theorem of_append {A : Type} (xs ys : List A) :
    DList.of (xs ++ ys) = (DList.of xs).append (DList.of ys) := sorry
-- #endregion

-- #region round_trips
/-- Out and in again gives the same function, without any assumption. -/
theorem toY_fromY {A B : Type} (btoa : B → A) : toY (fromY btoa) = btoa := sorry

/-- The other round trip needs naturality. -/
theorem fromY_toY {A B : Type} (poly : {X : Type} → (A → X) → (B → X))
    (natural : ∀ {X Y : Type} (g : X → Y) (k : A → X), g ∘ poly k = poly (g ∘ k))
    {X : Type} (k : A → X) : fromY (toY poly) k = poly k := sorry
-- #endregion

/-! ### The lemma is natural -/

-- #region lemma_natural
/-- Natural in `F`: apply `Φ` before or after reading off. -/
theorem natural_in_F {a : C} {F G : Functor C Type} (Φ : NatTrans F G)
    (φ : NatTrans (homFrom a) F) : element (Φ.vcomp φ) = Φ.app a (element φ) := sorry

/-- Natural in `a`: move along `f` before or after reading off. -/
theorem natural_in_a {a b : C} {F : Functor C Type} (f : a ⟶ b)
    (φ : NatTrans (homFrom a) F) :
    element (φ.vcomp ((coyo C).map (A := ⟨b⟩) (B := ⟨a⟩) f)) = F.map f (element φ) := sorry
-- #endregion

end Cats.II.L5_1.Exercises
