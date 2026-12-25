/-
Lecture 4.2: EXERCISES. Replace each `sorry` with a proof.

New in this file:
  `c.p`, `c.q`, `c.obj`     the parts of a candidate `c`
  `h.1`, `h.2`              the two halves of an "and" `h`
  `⟨x, y⟩`                  builds an "and", an "exists" or a structure
  `constructor`             splits a goal "P and Q" (or "P ↔ Q") into two goals
  `h₁.trans h₂`, `h.symm`   chain two equations; turn one around
  `congrFun h x`            from `h : f = g` get `f x = g x`

`IsProduct c` is an "and": `hc.1` is existence, `hc.2` is uniqueness.
-/
import Cats.I.L4_2.Defs
namespace Cats.I.L4_2.Exercises
open Cats Cats.I.L2_1 Cats.I.L4_2
open Cats.I.L4_1 (Op NatLe IsTerminal)

universe u v
variable {Obj : Type u} [Category.{u, v} Obj]

/-! ### The opposite category -/

-- #region epi_op_mono
/-- Useful: `opArrow f` is `f` itself, and `C : Op Obj` contains the object `C.unop`. -/
theorem epi_op_mono {A B : Obj} (f : A ⟶ B) :
    Epi f ↔ Mono (opArrow f) := by
  sorry
-- #endregion

/-! ### Products of types: elements allowed -/

-- #region pair_isProduct
/-- Useful: `Prod.ext` proves two pairs equal from the equality of both components. -/
theorem pair_isProduct (A B : Type) : IsProduct (pair A B) := by
  sorry
-- #endregion

-- #region tooSmall_fails
/-- `¬ P` means `P → False`: start with `intro h`, and feed `h` a candidate that it cannot serve. -/
theorem tooSmall_fails : ¬ HasMediators tooSmall := by
  sorry
-- #endregion

-- #region tooBig_fails
/-- Find two different functions that both factorise the pair type through the triples. -/
theorem tooBig_fails : ¬ MediatorsUnique tooBig := by
  sorry
-- #endregion

-- #region halves_isProduct
/-- Useful: `omega` proves facts about `+`, `/ 2`, `% 2` and `≤` on numbers. -/
theorem halves_isProduct : IsProduct halves := by
  sorry
-- #endregion

/-! ### Products in any category: no elements available -/

-- #region self_mediator
/-- A product has only one way of factorising through itself. -/
theorem self_mediator {A B : Obj} (c : Candidate A B) (hc : IsProduct c)
    (k : c.obj ⟶ c.obj) (hk : Factorises c c k) : k = 𝟙 c.obj := by
  sorry
-- #endregion

-- #region product_unique
/-- The last part says that `m` is the only arrow that respects the projections.
You may use `self_mediator` from above, even while it still contains `sorry`. -/
theorem product_unique {A B : Obj} (c d : Candidate A B)
    (hc : IsProduct c) (hd : IsProduct d) :
    ∃ m : c.obj ⟶ d.obj, Factorises c d m ∧ IsIso m ∧
      ∀ m' : c.obj ⟶ d.obj, Factorises c d m' → m' = m := by
  sorry
-- #endregion

-- #region swap_isProduct
theorem swap_isProduct {A B : Obj} (c : Candidate A B) (hc : IsProduct c) :
    IsProduct (⟨c.obj, c.q, c.p⟩ : Candidate B A) := by
  sorry
-- #endregion

-- #region unit_isProduct
/-- `T` is a terminal object, and `t` is the arrow to it. -/
theorem unit_isProduct {A T : Obj} (hT : IsTerminal T) (t : A ⟶ T) :
    IsProduct (⟨A, 𝟙 A, t⟩ : Candidate A T) := by
  sorry
-- #endregion

-- #region fusion
/-- `m` is ⟨f, g⟩, and `n` is ⟨f ⊚ h, g ⊚ h⟩. -/
theorem fusion {A B X Y : Obj} (c : Candidate A B) (hc : IsProduct c)
    (f : X ⟶ A) (g : X ⟶ B) (h : Y ⟶ X)
    (m : X ⟶ c.obj) (hm : Factorises ⟨X, f, g⟩ c m)
    (n : Y ⟶ c.obj) (hn : Factorises ⟨Y, f ⊚ h, g ⊚ h⟩ c n) :
    m ⊚ h = n := by
  sorry
-- #endregion

/-! ### Products in an order -/

-- #region minimum_isProduct
/-- Useful: `Nat.le_min : c ≤ min a b ↔ c ≤ a ∧ c ≤ b`, and `.mpr` reads it from right to left. -/
theorem minimum_isProduct (a b : NatLe) : IsProduct (minimum a b) := by
  sorry
-- #endregion

end Cats.I.L4_2.Exercises
