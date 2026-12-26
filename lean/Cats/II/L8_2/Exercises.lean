/-
Lecture II 8.2: EXERCISES. Replace each `sorry` with a definition or a proof.

Open the `lean/` folder in an editor with Lean support, or run `lake build` in it.
A finished exercise makes the "declaration uses `sorry`" warning disappear.

From `Defs.lean`:
  `init.exist X`, `init.unique X g h`          the two halves of `init : IsInitial I`
  `term.exist X`, `term.unique X g h`          the two halves of `term : IsTerminal T`
  `list_initial E`, `stream_terminal E`        the examples
  `fusion_list h nil cons es`                  fusion, with the condition written out for one layer
  `hylo_unique c alg size smaller h eq x`      only `hylo` satisfies its equation

Tactics that are enough for this file:
  `induction n with`, `induction xs generalizing a with`
  `rw [h]`, `funext x`, `congrFun h x`, `congrArg f h`   as in part I
  `calc`, `show`, `omega`
  `exact absurd h (by decide)`                 when `h` is false and Lean can compute that
-/
import Cats.II.L8_2.Defs
namespace Cats.II.L8_2.Exercises
open Cats Cats.II.L8_2 Cats.I.L2_1
open Cats.II.L8_1 (IsInitial shape Tree runTree)

universe u v

/-! ### Catamorphisms -/

-- #region plus_times
def plusAlg (m : Nat) : NatF Nat → Nat :=
  sorry
def timesAlg (m : Nat) : NatF Nat → Nat :=
  sorry

theorem plus_correct (m n : Nat) : cataNat (plusAlg m) n = m + n := by
  sorry
theorem times_correct (m n : Nat) : cataNat (timesAlg m) n = m * n := by
  sorry
-- #endregion

-- #region factorial
def fact : Nat → Nat
  | 0     => 1
  | n + 1 => (n + 1) * fact n

def factAlg : NatF (Nat × Nat) → Nat × Nat :=
  sorry

/-- Say first what the two parts of the pair are to be, by filling in `other`. -/
def other : Nat → Nat :=
  sorry

theorem fact_pair (n : Nat) : cataNat factAlg n = (other n, fact n) := by
  sorry
-- #endregion

-- #region glue
/-- What a catamorphism has glued stays glued under one more layer. -/
theorem stays_glued {E A : Type} (alg : ListF E A → A) (e : E) (xs ys : List E)
    (same : cataList alg xs = cataList alg ys) :
    cataList alg (e :: xs) = cataList alg (e :: ys) := by
  sorry

theorem tail_not_cata (alg : ListF Nat (List Nat) → List Nat) :
    ¬ ∀ es, cataList alg es = es.tail := by
  sorry
-- #endregion

-- #region pair_alg
def pairAlg {E A B : Type} (f : ListF E A → A) (g : ListF E B → B) : ListF E (A × B) → A × B :=
  sorry

theorem one_pass {E A B : Type} (f : ListF E A → A) (g : ListF E B → B) (es : List E) :
    cataList (pairAlg f g) es = (cataList f es, cataList g es) := by
  sorry
-- #endregion

-- #region foldl
/-- The carrier is `A → A`. -/
def foldlAlg {E A : Type} (step : A → E → A) : ListF E (A → A) → (A → A) :=
  sorry

theorem foldl_correct {E A : Type} (step : A → E → A) (es : List E) (a : A) :
    cataList (foldlAlg step) es a = es.foldl step a := by
  sorry
-- #endregion

/-! ### Fusion -/

-- #region reflection
theorem rebuild {C : Type u} [Category.{u, v} C] {F : Functor C C} {I : Algebra F}
    (init : IsInitial I) (m : I ⟶ I) : m = 𝟙 I := by
  sorry
-- #endregion

-- #region absorb
def mapAlg {X Y : Type} (f : X → Y) : ListF X (List Y) → List Y
  | .nil       => []
  | .cons x ys => f x :: ys

def absorbAlg {X Y A : Type} (f : X → Y) (alg : ListF Y A → A) : ListF X A → A :=
  sorry

theorem absorb {X Y A : Type} (f : X → Y) (alg : ListF Y A → A) (xs : List X) :
    cataList alg (cataList (mapAlg f) xs) = cataList (absorbAlg f alg) xs := by
  sorry
-- #endregion

/-! ### Coalgebras -/

-- #region squares
/-- Put out `s`, then add the odd number `d`. No multiplication. -/
def adding : Nat × Nat → Nat × (Nat × Nat) := fun (s, d) => (s, (s + d, d + 2))

/-- Translate the seeds of `squares` into seeds of `adding`. -/
def translate (n : Nat) : Nat × Nat :=
  sorry

theorem translate_step (n : Nat) :
    adding (translate n) = ((squares n).1, translate (squares n).2) := by
  sorry

theorem same_squares (n : Nat) : anaStream adding (translate n) = anaStream squares n := by
  sorry
-- #endregion

-- #region colambek
theorem colambek {C : Type u} [Category.{u, v} C] {F : Functor C C} {T : Coalgebra F}
    (term : IsTerminal T) : IsIso T.coact := by
  sorry
-- #endregion

-- #region behaviour
/-- A map of states that respects the machines keeps the behaviour of every state. -/
theorem same_language {L X Y : Type} (c : X → Bool × (L → X)) (d : Y → Bool × (L → Y)) (f : X → Y)
    (accepts : ∀ x, (d (f x)).1 = (c x).1)
    (moves : ∀ x l, (d (f x)).2 l = f ((c x).2 l)) (x : X) (w : List L) :
    language d (f x) w = language c x w := by
  sorry
-- #endregion

/-! ### Build, then consume -/

-- #region split
/-- Build the tree of all calls, and combine nothing: the algebra is `Tree.node`. -/
def grow {S : Type} {P : S → Type} {X : Type} (c : X → (shape S P).obj X) (size : X → Nat)
    (smaller : ∀ x (p : P (c x).1), size ((c x).2 p) < size x) : X → Tree S P :=
  hylo c (fun t => .node t.1 t.2) size smaller

theorem grow_then_cata {S : Type} {P : S → Type} {X A : Type} (c : X → (shape S P).obj X)
    (alg : (shape S P).obj A → A) (size : X → Nat)
    (smaller : ∀ x (p : P (c x).1), size ((c x).2 p) < size x) (x : X) :
    runTree ⟨A, alg⟩ (grow c size smaller x) = hylo c alg size smaller x := by
  sorry
-- #endregion

end Cats.II.L8_2.Exercises
