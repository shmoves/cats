/-
Lecture II 5.1: EXERCISES. Replace each `sorry` with a proof.

`yo C` sends an object `a` to `homTo a` and an arrow `f` to the family `f ⊚ -`.
  `α.app ⟨x⟩`          the component at `x`. The brackets `⟨x⟩` make an object of `Op C` out of `x`
  `phi α`, `phiTo α`   from II 4.2: `α` at the identity, for arrows out and for arrows in
  `is_composition α h` the lemma: `α.app ⟨x⟩ h = phiTo α ⊚ h`
  `NatTrans.ext h`     proves `α = β` from `h : ∀ x, α.app x = β.app x`
  `α.naturality k`     an equation between functions; `congrFun` applies it to one element

Useful: `rw [h]`, `funext x`, `h₁.trans h₂`, `h.symm`, `obtain ⟨f, hf⟩ := h`, and
`show t`, which restates the goal as `t` if both compute to the same thing.
-/
import Cats.II.L5_1.Defs
namespace Cats.II.L5_1.Exercises
open Cats Cats.II.L5_1 Cats.I.L2_1 Cats.II.L4_2

universe u
variable {C : Type u} [Category.{u, 0} C]

/-! ### Fully faithful -/

-- #region yo_faithful
/-- The embedding never merges two arrows. -/
theorem yo_faithful {a b : C} (f g : a ⟶ b) (h : (yo C).map f = (yo C).map g) : f = g := sorry
-- #endregion

-- #region yo_full
/-- Every natural transformation between hom-functors comes from an arrow. -/
theorem yo_full {a b : C} (α : NatTrans (homTo a) (homTo b)) :
    ∃ f : a ⟶ b, (yo C).map f = α := sorry
-- #endregion

-- #region coyo_full
/-- The other embedding is full too. Look at the ends of `f`. -/
theorem coyo_full {a b : C} (α : NatTrans (homFrom a) (homFrom b)) :
    ∃ f : b ⟶ a, ∀ (x : C) (h : a ⟶ x), α.app x h = h ⊚ f := sorry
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
    (α : M → M) (natural : ∀ h k, α (mul h k) = mul (α h) k) :
    ∀ h, α h = mul (α one) h := sorry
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
/-- Change the functor along `Φ` and the object along `f`, both at once. -/
theorem natural_in_both {a b : C} {F G : Functor C Type} (Φ : NatTrans F G) (f : a ⟶ b)
    (α : NatTrans (homFrom a) F) :
    phi ((Φ.vcomp α).vcomp ((coyo C).map (A := ⟨b⟩) (B := ⟨a⟩) f)) = G.map f (Φ.app a (phi α)) := sorry
-- #endregion

end Cats.II.L5_1.Exercises
