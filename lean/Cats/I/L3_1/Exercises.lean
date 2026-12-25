/-
Lecture 3.1: EXERCISES. Replace each `sorry` with a proof or a definition.
The tactics listed at the top of `Cats/I/L2_1/Exercises.lean` are enough, plus `induction`.
-/
import Cats.I.L3_1.Defs
namespace Cats.I.L3_1.Exercises
open Cats Cats.I.L2_1 Cats.I.L3_1

universe u v

/-! ### Paths form a category -/

-- #region path_laws
theorem comp_stay {G : Graph} {a b : G.Node} (p : Path G a b) : p.comp (.stay a) = p := by
  sorry

theorem comp_assoc {G : Graph} {a b c d : G.Node}
    (r : Path G c d) (q : Path G b c) (p : Path G a b) :
    (r.comp q).comp p = r.comp (q.comp p) := by
  sorry
-- #endregion

-- #region length_comp
theorem length_comp {G : Graph} {a b c : G.Node} (q : Path G b c) (p : Path G a b) :
    (q.comp p).length = q.length + p.length := by
  sorry
-- #endregion

/-! ### Thin categories and preorders -/

-- #region thin_iso
theorem thin_iso {Obj : Type u} [Category.{u, v} Obj] (thin : Thin Obj)
    {A B : Obj} (f : A ⟶ B) (g : B ⟶ A) : IsIso f := by
  sorry
-- #endregion

-- #region related_preorder
theorem related_refl {Obj : Type u} [Category.{u, v} Obj] (A : Obj) : Related A A := by
  sorry

theorem related_trans {Obj : Type u} [Category.{u, v} Obj] {A B C : Obj}
    (h₁ : Related A B) (h₂ : Related B C) : Related A C := by
  sorry
-- #endregion

/-! ### Monoids -/

-- #region unit_unique
/-- `l` is only assumed to be a unit on the left, and `r` only on the right. -/
theorem unit_unique (M : Monoid) (l r : M.Carrier)
    (hl : ∀ a, M.mul l a = a) (hr : ∀ a, M.mul a r = a) : l = r := by
  sorry
-- #endregion

-- #region end_monoid
/-- The arrows from `X` to itself form a monoid. (`Category.{u, 0}` says that the arrows
between two objects form an ordinary `Type`, because `Carrier` has to be one.) -/
def endMonoid {Obj : Type u} [Category.{u, 0} Obj] (X : Obj) : Monoid where
  Carrier := X ⟶ X
  mul     := sorry
  one     := sorry
  one_mul := sorry
  mul_one := sorry
  mul_assoc := sorry
-- #endregion

-- #region cayley
theorem act_one (M : Monoid) : M.act M.one = id := by
  sorry

theorem act_mul (M : Monoid) (m n : M.Carrier) : M.act (M.mul m n) = M.act m ∘ M.act n := by
  sorry

theorem act_injective (M : Monoid) : Injective M.act := by
  sorry
-- #endregion

end Cats.I.L3_1.Exercises
