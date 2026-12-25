/-
Lecture 6.2: EXERCISES. Replace each `sorry` with a proof or a definition.

Open the `lean/` folder in VS Code (with the Lean 4 extension), or run `lake build` in it.
A finished exercise makes the "declaration uses `sorry`" warning disappear.

Equations you can rewrite with, from `Defs.lean`:
  `mapOption_none`, `mapOption_some`, `mapList_nil`, `mapList_cons`, `id_def`
  and from Lean itself `Function.comp_apply : (g ∘ f) x = g (f x)`

Tactics that are enough for this file:
  `rw [h]`, `rw [← h]`         rewrite with an equation, forwards (inline) or backwards (refactor)
  `rfl`                        both sides compute to the same thing
  `funext x`                   to show that two functions are equal, show it at an arbitrary x
  `congrFun h x`               from `h : p = q` get `p x = q x`
  `cases m with`               one goal per constructor
  `induction xs with`          the same, plus an induction hypothesis for the smaller part
  `contradiction`              a hypothesis is plainly false, such as `none = some x`
-/
import Cats.L6_2.Defs
namespace Cats.L6_2.Exercises
open Cats Cats.L6_2

universe u v

/-! ### Equality of functions -/

-- #region fun_eq
theorem fun_eq : (fun b : Bool => if b then false else true) = not := by
  sorry

theorem fun_ne : (fun n : Nat => n * n) ≠ (fun n => n + n) := by
  sorry
-- #endregion

/-! ### The functor laws for Option -/

-- #region mapOption_comp
theorem mapOption_comp {A B C : Type} (g : B → C) (f : A → B) (m : Option A) :
    mapOption (g ∘ f) m = (mapOption g ∘ mapOption f) m := by
  sorry
-- #endregion

-- #region dropMap_laws
theorem dropMap_comp {A B C : Type} (g : B → C) (f : A → B) :
    dropMap (g ∘ f) = dropMap g ∘ dropMap f := by
  sorry

theorem dropMap_not_id : ¬ ∀ (A : Type) (m : Option A), dropMap id m = m := by
  sorry
-- #endregion

/-! ### The theorem for free, and why it needs parametricity -/

-- #region free_comp
/-- `squares` is the free theorem: `fmap` turns commuting squares into commuting squares. -/
theorem free_comp {F : Type → Type} (fmap : {A B : Type} → (A → B) → F A → F B)
    (fmap_id : ∀ A : Type, fmap (id : A → A) = id)
    (squares : ∀ {A B C D : Type} (p : A → B) (k : B → D) (h : A → C) (q : C → D),
      k ∘ p = q ∘ h → fmap k ∘ fmap p = fmap q ∘ fmap h)
    {A B C : Type} (g : B → C) (f : A → B) :
    fmap (g ∘ f) = fmap g ∘ fmap f := by
  sorry
-- #endregion

-- #region spyMap_laws
/-- Useful: `unfold spyMap`, then `ite_eq_left` (the condition is true). -/
theorem spyMap_id {A : Type} (m : Option A) : spyMap id m = m := by
  sorry

theorem bool_ne_unit : Bool ≠ Unit := by
  sorry

/-- Useful: `ite_eq_right` (the condition is false). -/
theorem spyMap_not_comp :
    ¬ ∀ (A B C : Type) (g : B → C) (f : A → B), spyMap (g ∘ f) = spyMap g ∘ spyMap f := by
  sorry
-- #endregion

/-! ### Induction -/

-- #region mapList_comp
theorem mapList_comp {A B C : Type} (g : B → C) (f : A → B) (xs : List A) :
    mapList (g ∘ f) xs = mapList g (mapList f xs) := by
  sorry
-- #endregion

-- #region length_map
/-- Useful: `List.length_cons : (x :: xs).length = xs.length + 1`. -/
theorem length_map {A B : Type} (f : A → B) (xs : List A) :
    (mapList f xs).length = xs.length := by
  sorry
-- #endregion

-- #region tree
def mapTree {A B : Type} (f : A → B) : Tree A → Tree B :=
  sorry

theorem mapTree_id {A : Type} (t : Tree A) : mapTree id t = t := by
  sorry

instance : Mappable Tree where
  fmap := mapTree
-- #endregion

/-! ### Reader -/

-- #region post
theorem post_id {Obj : Type u} [Category.{u, v} Obj] {R A : Obj} (g : R ⟶ A) :
    𝟙 A ⊚ g = g := by
  sorry

theorem post_comp {Obj : Type u} [Category.{u, v} Obj] {R A B C : Obj}
    (h : B ⟶ C) (f : A ⟶ B) (g : R ⟶ A) :
    (h ⊚ f) ⊚ g = h ⊚ (f ⊚ g) := by
  sorry
-- #endregion

-- #region contramap
/-- Let the types guide you: there is only one sensible way to fit the pieces together. -/
def contramap {A B : Type} (f : B → A) (p : A → Bool) : B → Bool :=
  sorry
-- #endregion

/-! ### Containers -/

-- #region pair
def toPair {A : Type} (g : Bool → A) : A × A :=
  sorry
def ofPair {A : Type} (p : A × A) : Bool → A :=
  sorry

theorem ofPair_toPair {A : Type} (g : Bool → A) : ofPair (toPair g) = g := by
  sorry

theorem toPair_ofPair {A : Type} (p : A × A) : toPair (ofPair p) = p := by
  sorry
-- #endregion

-- #region no_extract
/-- `Empty` is the type with no values. From `e : Empty` you get anything: `e.elim`. -/
theorem no_extract (extract : (A : Type) → Option A → A) : False := by
  sorry

theorem no_extract_reader (extract : (R A : Type) → Reader R A → A) : False := by
  sorry
-- #endregion

-- #region ask
/-- A functor that asks questions about an `A` it never shows. -/
def Ask (A : Type) : Type := (A → Bool) → Bool

def mapAsk {A B : Type} (f : A → B) (k : Ask A) : Ask B :=
  sorry
-- #endregion

end Cats.L6_2.Exercises
