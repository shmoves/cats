/-
Lecture II 8.2: solutions. Try Exercises.lean first.
-/
import Cats.II.L8_2.Defs
namespace Cats.II.L8_2.Solutions
open Cats Cats.II.L8_2 Cats.I.L2_1
open Cats.II.L8_1 (IsInitial shape Tree runTree)

universe u v

/-! ### Catamorphisms -/

-- #region plus_times
def plusAlg (m : Nat) : NatF Nat → Nat := startStep m (· + 1)
def timesAlg (m : Nat) : NatF Nat → Nat := startStep 0 (· + m)

theorem plus_correct (m n : Nat) : cataNat (plusAlg m) n = m + n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (· + 1) ih

theorem times_correct (m n : Nat) : cataNat (timesAlg m) n = m * n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (· + m) ih
-- #endregion

-- #region factorial
def fact : Nat → Nat
  | 0     => 1
  | n + 1 => (n + 1) * fact n

/-- The carrier holds the number itself and its factorial. -/
def factAlg : NatF (Nat × Nat) → Nat × Nat
  | .zero        => (0, 1)
  | .succ (n, f) => (n + 1, (n + 1) * f)

theorem fact_pair (n : Nat) : cataNat factAlg n = (n, fact n) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (fun p => factAlg (.succ p)) ih
-- #endregion

-- #region glue
/-- What a catamorphism has glued stays glued under one more layer. -/
theorem stays_glued {E A : Type} (alg : ListF E A → A) (e : E) (xs ys : List E)
    (same : cataList alg xs = cataList alg ys) :
    cataList alg (e :: xs) = cataList alg (e :: ys) :=
  congrArg (fun a => alg (.cons e a)) same

theorem tail_not_cata (alg : ListF Nat (List Nat) → List Nat) :
    ¬ ∀ es, cataList alg es = es.tail := by
  intro h
  have same : cataList alg [1] = cataList alg [2] := (h [1]).trans (h [2]).symm
  have e := stays_glued alg 0 [1] [2] same
  rw [h, h] at e            -- e : [1] = [2]
  exact absurd e (by decide)
-- #endregion

-- #region pair_alg
def pairAlg {E A B : Type} (f : ListF E A → A) (g : ListF E B → B) : ListF E (A × B) → A × B
  | .nil           => (f .nil, g .nil)
  | .cons e (a, b) => (f (.cons e a), g (.cons e b))

theorem one_pass {E A B : Type} (f : ListF E A → A) (g : ListF E B → B) (es : List E) :
    cataList (pairAlg f g) es = (cataList f es, cataList g es) := by
  induction es with
  | nil => rfl
  | cons e es ih => exact congrArg (fun p => pairAlg f g (.cons e p)) ih
-- #endregion

-- #region foldl
/-- The carrier is `A → A`: a list becomes "what to do with the value collected so far". -/
def foldlAlg {E A : Type} (step : A → E → A) : ListF E (A → A) → (A → A)
  | .nil      => fun a => a
  | .cons e k => fun a => k (step a e)

theorem foldl_correct {E A : Type} (step : A → E → A) (es : List E) (a : A) :
    cataList (foldlAlg step) es a = es.foldl step a := by
  induction es generalizing a with
  | nil => rfl
  | cons e es ih => exact ih (step a e)
-- #endregion

/-! ### Fusion -/

-- #region reflection
theorem rebuild {C : Type u} [Category.{u, v} C] {F : Functor C C} {I : Algebra F}
    (init : IsInitial I) (m : I ⟶ I) : m = 𝟙 I :=
  init.unique I m (𝟙 I)

example (es : List Nat) : cataList (listAlg Nat).act es = es :=
  congrFun (congrArg Algebra.Hom.arrow
    (rebuild (list_initial Nat) ⟨cataList (listAlg Nat).act, by funext t; cases t <;> rfl⟩)) es
-- #endregion

-- #region absorb
def mapAlg {X Y : Type} (f : X → Y) : ListF X (List Y) → List Y
  | .nil       => []
  | .cons x ys => f x :: ys

def absorbAlg {X Y A : Type} (f : X → Y) (alg : ListF Y A → A) : ListF X A → A
  | .nil      => alg .nil
  | .cons x a => alg (.cons (f x) a)

theorem absorb {X Y A : Type} (f : X → Y) (alg : ListF Y A → A) (xs : List X) :
    cataList alg (cataList (mapAlg f) xs) = cataList (absorbAlg f alg) xs :=
  fusion_list (cataList alg) rfl (fun _ _ => rfl) xs
-- #endregion

/-! ### Coalgebras -/

-- #region squares
/-- Put out `s`, then add the odd number `d`. No multiplication. -/
def adding : Nat × Nat → Nat × (Nat × Nat) := fun (s, d) => (s, (s + d, d + 2))

/-- Translate the seeds of `squares` into seeds of `adding`. -/
def translate (n : Nat) : Nat × Nat := (n * n, 2 * n + 1)

theorem translate_step (n : Nat) :
    adding (translate n) = ((squares n).1, translate (squares n).2) := by
  have s : n * n + (2 * n + 1) = (n + 1) * (n + 1) := by
    rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
  have d : 2 * n + 1 + 2 = 2 * (n + 1) + 1 := by omega
  show (n * n, (n * n + (2 * n + 1), 2 * n + 1 + 2)) = (n * n, ((n + 1) * (n + 1), 2 * (n + 1) + 1))
  rw [s, d]

theorem same_squares (n : Nat) : anaStream adding (translate n) = anaStream squares n := by
  let A : Coalgebra (streamF Nat) := ⟨Nat, squares⟩
  let B : Coalgebra (streamF Nat) := ⟨Nat × Nat, adding⟩
  let t : A ⟶ B := ⟨translate, funext translate_step⟩
  let anaA : A ⟶ streamCo Nat := ⟨anaStream squares, rfl⟩
  let anaB : B ⟶ streamCo Nat := ⟨anaStream adding, rfl⟩
  exact congrFun (congrArg Coalgebra.Hom.arrow ((stream_terminal Nat).unique A (anaB ⊚ t) anaA)) n
-- #endregion

-- #region colambek
theorem colambek {C : Type u} [Category.{u, v} C] {F : Functor C C} {T : Coalgebra F}
    (term : IsTerminal T) : IsIso T.coact := by
  let T' : Coalgebra F := ⟨F.obj T.carrier, F.map T.coact⟩      -- one more layer
  obtain ⟨m⟩ := term.exist T'
  let out : T ⟶ T' := ⟨T.coact, rfl⟩                            -- both paths are the same
  have round : m ⊚ out = 𝟙 T := term.unique T _ _
  have mo : m.arrow ⊚ T.coact = 𝟙 T.carrier := congrArg Coalgebra.Hom.arrow round
  refine ⟨m.arrow, mo, ?_⟩
  calc T.coact ⊚ m.arrow
    _ = F.map m.arrow ⊚ F.map T.coact := m.comm
    _ = F.map (m.arrow ⊚ T.coact) := (F.map_comp _ _).symm
    _ = F.map (𝟙 T.carrier) := by rw [mo]
    _ = 𝟙 (F.obj T.carrier) := F.map_id _
-- #endregion

-- #region behaviour
/-- A map of states that respects the machines keeps the behaviour of every state. -/
theorem same_language {L X Y : Type} (c : X → Bool × (L → X)) (d : Y → Bool × (L → Y)) (f : X → Y)
    (accepts : ∀ x, (d (f x)).1 = (c x).1)
    (moves : ∀ x l, (d (f x)).2 l = f ((c x).2 l)) (x : X) (w : List L) :
    language d (f x) w = language c x w := by
  induction w generalizing x with
  | nil => exact accepts x
  | cons l w ih =>
    show language d ((d (f x)).2 l) w = language c ((c x).2 l) w
    rw [moves, ih]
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
  apply hylo_unique c alg size smaller (fun x => runTree ⟨A, alg⟩ (grow c size smaller x))
  intro x
  show runTree ⟨A, alg⟩ (grow c size smaller x) = _
  rw [grow, hylo]
  rfl
-- #endregion

end Cats.II.L8_2.Solutions
