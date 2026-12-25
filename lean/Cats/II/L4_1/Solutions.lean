/-
Lecture II 4.1: SOLUTIONS.
-/
import Cats.II.L4_1.Defs
namespace Cats.II.L4_1.Solutions
open Cats Cats.II.L4_1 Cats.I.L2_1

universe u
variable {C : Type u} [Category.{u, 0} C]

/-! ### Representable or not -/

-- #region pair
/-- Pairs are functions out of `Bool`. -/
def pairRepresentation : Representation pairF where
  rep := Bool
  tabulate := { app := fun _ h => (h false, h true), naturality := fun _ => rfl }
  index := {
    app := fun _ p => fun b => match b with
      | false => p.1
      | true  => p.2
    naturality := fun _ => by funext p b; cases b <;> rfl }
  index_tabulate _ h := by funext b; cases b <;> rfl
  tabulate_index _ p := rfl
-- #endregion

-- #region not_representable
theorem option_not_representable : ¬ Representable optionF := by
  intro ⟨R⟩
  have h : (none : Option Unit) = some () := one_shape R none (some ())
  contradiction

theorem nonEmpty_not_representable : ¬ Representable nonEmptyF := by
  intro ⟨R⟩
  -- lists of length one and two
  have h : (((), []) : Unit × List Unit) = ((), [()]) := one_shape R ((), []) ((), [()])
  exact absurd (congrArg Prod.snd h) (by simp)
-- #endregion

/-! ### Naturality -/

-- #region button
def swapRepresentation : Representation swapF where
  rep := .dot
  tabulate := NatTrans.id _
  index := NatTrans.id _
  index_tabulate _ _ := rfl
  tabulate_index _ _ := rfl

theorem still_not_representable : ¬ Representable stillF := by
  intro ⟨R⟩
  -- the square of the button: pressing it changes the key, but not the table
  have sq : R.index.app .dot true = !(R.index.app .dot true) := by
    have := congrFun (R.index.naturality (A := .dot) (B := .dot) true) true
    exact (this.symm.trans (Bool.true_xor _))
  generalize R.index.app .dot true = b at sq
  revert sq
  exact (Bool.eq_not_self b).mp
-- #endregion

-- #region rep_unique
/-- Two objects that represent the same functor are isomorphic. -/
theorem rep_unique {F : Functor C Type} (R S : Representation F) :
    ∃ p : R.rep ⟶ S.rep, IsIso p := by
  -- half of the work, once for each direction
  have half : ∀ R S : Representation F,
      S.index.app R.rep R.keys ⊚ R.index.app S.rep S.keys = 𝟙 R.rep := by
    intro R S
    let q : S.rep ⟶ R.rep := S.index.app R.rep R.keys
    -- the square of `q` for `R.index`, started at `S.keys`
    have square : q ⊚ R.index.app S.rep S.keys = R.index.app R.rep (F.map q S.keys) :=
      congrFun (R.index.naturality q) S.keys
    -- mapping `q` over the keys of `S` gives the keys of `R`
    have keys : F.map q S.keys = R.keys :=
      (S.tabulate_eq R.rep q).symm.trans (S.tabulate_index R.rep R.keys)
    exact square.trans ((congrArg (R.index.app R.rep) keys).trans (R.index_tabulate R.rep (𝟙 R.rep)))
  exact ⟨R.index.app S.rep S.keys, S.index.app R.rep R.keys, half R S, half S R⟩
-- #endregion

/-! ### Working with tables -/

-- #region zipWith
def zipWith {F : Functor Type Type} (R : Representation F) {A B D : Type}
    (h : A → B → D) (s : F.obj A) (t : F.obj B) : F.obj D :=
  R.tabulate.app D (fun r => h (R.index.app A s r) (R.index.app B t r))

/-- Looking something up in the combined table. -/
theorem index_zipWith {F : Functor Type Type} (R : Representation F) {A B D : Type}
    (h : A → B → D) (s : F.obj A) (t : F.obj B) (r : R.rep) :
    R.index.app D (zipWith R h s t) r = h (R.index.app A s r) (R.index.app B t r) :=
  congrFun (R.index_tabulate D _) r
-- #endregion

-- #region transpose
/-- An `F`-table of `G`-tables becomes a `G`-table of `F`-tables. -/
def transpose {F G : Functor Type Type} (R : Representation F) (S : Representation G) {A : Type}
    (t : F.obj (G.obj A)) : G.obj (F.obj A) :=
  S.tabulate.app _ (fun s => R.tabulate.app _ (fun r => S.index.app _ (R.index.app _ t r) s))

theorem index_transpose {F G : Functor Type Type} (R : Representation F) (S : Representation G)
    {A : Type} (t : F.obj (G.obj A)) (r : R.rep) (s : S.rep) :
    R.index.app A (S.index.app _ (transpose R S t) s) r = S.index.app A (R.index.app _ t r) s := by
  unfold transpose
  rw [S.index_tabulate, R.index_tabulate]
-- #endregion

-- #region board_unique
/-- The two equations on the board leave no choice: there is only one such function. -/
theorem board_unique {A : Type} (T : (Nat → A) → Stream A)
    (board : ∀ f, T f = Stream.cons (f 0) (T (fun n => f (n + 1)))) :
    ∀ (n : Nat) (f : Nat → A), T f n = f n := by
  intro n
  induction n with
  | zero => intro f; rw [board f]; rfl
  | succ n ih =>
    intro f
    calc T f (n + 1)
        = Stream.cons (f 0) (T (fun k => f (k + 1))) (n + 1) := by rw [← board f]
      _ = T (fun k => f (k + 1)) n                           := rfl
      _ = f (n + 1)                                          := ih _
-- #endregion

-- #region tree
/-- Walk down the tree, one turn after the other. -/
def treeIndex {A : Type} (t : Tree A) : List Bool → A
  | []         => t.root
  | false :: p => treeIndex t.left p
  | true :: p  => treeIndex t.right p

/-- Walking down finds the entry that the rule gives. -/
theorem treeIndex_eq {A : Type} (t : Tree A) (p : List Bool) : treeIndex t p = t p := by
  induction p generalizing t with
  | nil => rfl
  | cons b p ih => cases b <;> exact ih _
-- #endregion

/-! ### Counting the work -/

-- #region fib_calls
def fib : Nat → Nat
  | 0     => 0
  | 1     => 1
  | n + 2 => fib (n + 1) + fib n

theorem fib_calls : ∀ n, (fibSlow n).2 + 1 = 2 * fib (n + 1)
  | 0     => rfl
  | 1     => rfl
  | n + 2 => by
    have h₁ := fib_calls (n + 1)
    have h₂ := fib_calls n
    show (fibSlow (n + 1)).2 + (fibSlow n).2 + 1 + 1 = 2 * (fib (n + 2) + fib (n + 1))
    have e : fib (n + 1 + 1) = fib (n + 2) := rfl
    rw [e] at h₁
    omega
-- #endregion

end Cats.II.L4_1.Solutions
