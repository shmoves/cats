/-
Lecture II 4.1: EXERCISES. Replace each `sorry` with a proof or a definition.

Open the `lean/` folder in VS Code (with the Lean 4 extension), or run `lake build` in it.
A finished exercise makes the "declaration uses `sorry`" warning disappear.

From `Defs.lean`, for `R : Representation F`:
  `R.rep`                                      the representing object
  `R.tabulate.app x : (R.rep ⟶ x) → F.obj x`   from an arrow to a table
  `R.index.app x : F.obj x → (R.rep ⟶ x)`      and back
  `R.index_tabulate x h`, `R.tabulate_index x t`   the two round trips
  `R.keys`, `R.tabulate_eq x h`                the table of keys, and why it decides everything

Tactics that are enough for this file:
  `rw [h]`, `funext x`, `congrFun h x`, `congrArg f h`   as in part I
  `intro ⟨R⟩`           to refute `Representable F`: assume a representation `R`
  `contradiction`       closes a goal when a hypothesis is impossible, such as `none = some ()`
  `induction n generalizing f with`   induction, with a hypothesis for every `f`
  `omega`               solves linear equations and inequalities between natural numbers
-/
import Cats.II.L4_1.Defs
namespace Cats.II.L4_1.Exercises
open Cats Cats.II.L4_1 Cats.I.L2_1

universe u
variable {C : Type u} [Category.{u, 0} C]

/-! ### Representable or not -/

-- #region pair
/-- Pairs are functions out of `Bool`. -/
def pairRepresentation : Representation pairF :=
  sorry
-- #endregion

-- #region not_representable
theorem option_not_representable : ¬ Representable optionF := by
  sorry

theorem nonEmpty_not_representable : ¬ Representable nonEmptyF := by
  sorry
-- #endregion

/-! ### Naturality -/

-- #region button
def swapRepresentation : Representation swapF :=
  sorry

theorem still_not_representable : ¬ Representable stillF := by
  sorry
-- #endregion

-- #region rep_unique
/-- Two objects that represent the same functor are isomorphic. -/
theorem rep_unique {F : Functor C Type} (R S : Representation F) :
    ∃ p : R.rep ⟶ S.rep, IsIso p := by
  sorry
-- #endregion

/-! ### Working with tables -/

-- #region zipWith
def zipWith {F : Functor Type Type} (R : Representation F) {A B D : Type}
    (h : A → B → D) (s : F.obj A) (t : F.obj B) : F.obj D :=
  sorry

/-- Looking something up in the combined table. -/
theorem index_zipWith {F : Functor Type Type} (R : Representation F) {A B D : Type}
    (h : A → B → D) (s : F.obj A) (t : F.obj B) (r : R.rep) :
    R.index.app D (zipWith R h s t) r = h (R.index.app A s r) (R.index.app B t r) := by
  sorry
-- #endregion

-- #region transpose
/-- An `F`-table of `G`-tables becomes a `G`-table of `F`-tables. -/
def transpose {F G : Functor Type Type} (R : Representation F) (S : Representation G) {A : Type}
    (t : F.obj (G.obj A)) : G.obj (F.obj A) :=
  sorry

theorem index_transpose {F G : Functor Type Type} (R : Representation F) (S : Representation G)
    {A : Type} (t : F.obj (G.obj A)) (r : R.rep) (s : S.rep) :
    R.index.app A (S.index.app _ (transpose R S t) s) r = S.index.app A (R.index.app _ t r) s := by
  sorry
-- #endregion

-- #region board_unique
/-- The two equations on the board leave no choice: there is only one such function. -/
theorem board_unique {A : Type} (T : (Nat → A) → Stream A)
    (board : ∀ f, T f = Stream.cons (f 0) (T (fun n => f (n + 1)))) :
    ∀ (n : Nat) (f : Nat → A), T f n = f n := by
  sorry
-- #endregion

-- #region tree
/-- Walk down the tree, one turn after the other. -/
def treeIndex {A : Type} (t : Tree A) : List Bool → A :=
  sorry

/-- Walking down finds the entry that the rule gives. -/
theorem treeIndex_eq {A : Type} (t : Tree A) (p : List Bool) : treeIndex t p = t p := by
  sorry
-- #endregion

/-! ### Counting the work -/

-- #region fib_calls
def fib : Nat → Nat
  | 0     => 0
  | 1     => 1
  | n + 2 => fib (n + 1) + fib n

theorem fib_calls : ∀ n, (fibSlow n).2 + 1 = 2 * fib (n + 1) := by
  sorry
-- #endregion

end Cats.II.L4_1.Exercises
