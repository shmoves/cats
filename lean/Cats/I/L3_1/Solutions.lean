/-
Lecture 3.1: SOLUTIONS. Spoilers! Work in `Exercises.lean` first.
-/
import Cats.I.L3_1.Defs
namespace Cats.I.L3_1.Solutions
open Cats Cats.I.L2_1 Cats.I.L3_1
set_option warn.classDefReducibility false

universe u v

-- #region path_laws
theorem comp_stay {G : Graph} {a b : G.Node} (p : Path G a b) : p.comp (.stay a) = p := by
  induction p with
  | stay => rfl
  | step e q ih => exact congrArg (Path.step e) ih

theorem comp_assoc {G : Graph} {a b c d : G.Node}
    (r : Path G c d) (q : Path G b c) (p : Path G a b) :
    (r.comp q).comp p = r.comp (q.comp p) := by
  induction r with
  | stay => rfl
  | step e r' ih => exact congrArg (Path.step e) ih
-- #endregion

-- #region free
/-- The free category on `G`: objects are nodes, arrows are paths. -/
def freeCategory (G : Graph) : Category G.Node where
  Hom      := Path G
  id a     := .stay a
  comp q p := q.comp p
  id_comp _ := rfl
  comp_id  := comp_stay
  assoc    := comp_assoc
-- #endregion

-- #region length_comp
theorem length_comp {G : Graph} {a b c : G.Node} (q : Path G b c) (p : Path G a b) :
    (q.comp p).length = q.length + p.length := by
  induction q with
  | stay => exact (Nat.zero_add _).symm
  | step e q' ih =>
    -- goal: (q'.comp p).length + 1 = (q'.length + 1) + p.length
    show (q'.comp p).length + 1 = (q'.length + 1) + p.length
    rw [ih]
    omega
-- #endregion

-- #region thin_iso
theorem thin_iso {Obj : Type u} [Category.{u, v} Obj] (thin : Thin Obj)
    {A B : Obj} (f : A ⟶ B) (g : B ⟶ A) : IsIso f :=
  ⟨g, thin _ _ _ _, thin _ _ _ _⟩
-- #endregion

-- #region related_preorder
theorem related_refl {Obj : Type u} [Category.{u, v} Obj] (A : Obj) : Related A A :=
  ⟨𝟙 A⟩

theorem related_trans {Obj : Type u} [Category.{u, v} Obj] {A B C : Obj}
    (h₁ : Related A B) (h₂ : Related B C) : Related A C := by
  obtain ⟨f⟩ := h₁
  obtain ⟨g⟩ := h₂
  exact ⟨g ⊚ f⟩
-- #endregion

-- #region unit_unique
theorem unit_unique (M : Monoid) (l r : M.Carrier)
    (hl : ∀ a, M.mul l a = a) (hr : ∀ a, M.mul a r = a) : l = r := by
  calc l = M.mul l r := (hr l).symm
    _    = r         := hl r
-- #endregion

-- #region end_monoid
def endMonoid {Obj : Type u} [Category.{u, 0} Obj] (X : Obj) : Monoid where
  Carrier := X ⟶ X
  mul g f := g ⊚ f
  one     := 𝟙 X
  one_mul := Category.id_comp
  mul_one := Category.comp_id
  mul_assoc := Category.assoc
-- #endregion

-- #region round_trip
/-- Monoid to category and back again: the same monoid, by definition. -/
theorem round_trip (M : Monoid) : @endMonoid Unit M.toCategory () = M := rfl
-- #endregion

-- #region cayley
theorem act_one (M : Monoid) : M.act M.one = id := by
  funext x
  exact M.one_mul x

theorem act_mul (M : Monoid) (m n : M.Carrier) : M.act (M.mul m n) = M.act m ∘ M.act n := by
  funext x
  exact M.mul_assoc m n x

theorem act_injective (M : Monoid) : Injective M.act := by
  intro m n h
  calc m = M.mul m M.one := (M.mul_one m).symm
    _    = M.mul n M.one := congrFun h M.one
    _    = n             := M.mul_one n
-- #endregion

end Cats.I.L3_1.Solutions
