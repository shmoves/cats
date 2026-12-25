/-
Lecture II 1.1: SOLUTIONS. Spoilers! Work in `Exercises.lean` first.
-/
import Cats.II.L1_1.Defs
namespace Cats.II.L1_1.Solutions
open Cats.II.L1_1

-- #region fact_unique
theorem fact_unique (f : Nat → Nat) (h0 : f 0 = 1)
    (hs : ∀ n, f (n + 1) = (n + 1) * f n) : f = fact := by
  funext n
  induction n with
  | zero => exact h0
  | succ n ih =>
    calc f (n + 1)
        = (n + 1) * f n    := hs n
      _ = (n + 1) * fact n := by rw [ih]

/-- Without the first equation there are many solutions: any starting value will do. -/
theorem no_base (c : Nat) :
    ∃ f : Nat → Nat, f 0 = c ∧ ∀ n, f (n + 1) = (n + 1) * f n :=
  ⟨fun n => fact n * c, Nat.one_mul c, fun n => Nat.mul_assoc (n + 1) (fact n) c⟩
-- #endregion

-- #region root_unique
theorem root_unique (n r r' : Nat) (h : IsRoot n r) (h' : IsRoot n r') : r = r' := by
  have one : r ≤ r' := h'.2 r h.1     -- r' is the largest, and r is a candidate
  have two : r' ≤ r := h.2 r' h'.1    -- and the other way round
  exact Nat.le_antisymm one two
-- #endregion

-- #region root_local
theorem root_local (n r : Nat) : IsRoot n r ↔ LocalRoot n r := by
  constructor
  · intro ⟨fits, largest⟩
    refine ⟨fits, Nat.lt_of_not_le fun next => ?_⟩
    -- if the neighbour fitted too, it would have to be at most r
    exact Nat.not_succ_le_self r (largest (r + 1) next)
  · intro ⟨fits, neighbour⟩
    refine ⟨fits, fun s hs => Nat.le_of_not_lt fun big => ?_⟩
    -- s is at least r + 1, so its square is at least (r + 1)²: too big
    have : (r + 1) * (r + 1) ≤ s * s := Nat.mul_le_mul big big
    exact Nat.not_lt_of_le (Nat.le_trans this hs) neighbour
-- #endregion

-- #region root_mono
theorem root_mono (n m r t : Nat) (hr : IsRoot n r) (ht : IsRoot m t) (h : n ≤ m) : r ≤ t :=
  -- r² ≤ n ≤ m, so r is a candidate for m, and t is the largest of those
  ht.2 r (Nat.le_trans hr.1 h)
-- #endregion

-- #region root_correct
/-- The program `root` meets the specification. -/
theorem root_correct (n : Nat) : IsRoot n (root n) := by
  rw [root_local]
  induction n with
  | zero => exact ⟨Nat.le_refl 0, Nat.one_pos⟩
  | succ n ih =>
    obtain ⟨lo, hi⟩ := ih
    show LocalRoot (n + 1) (if (root n + 1) * (root n + 1) ≤ n + 1 then root n + 1 else root n)
    split
    · rename_i h
      refine ⟨h, ?_⟩
      have : (root n + 1) * (root n + 1) < (root n + 1 + 1) * (root n + 1 + 1) :=
        Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_succ_self _) (Nat.lt_succ_self _)
      omega
    · rename_i h
      exact ⟨by omega, by omega⟩
-- #endregion

-- #region live
theorem map_live {A B : Type} (f : A → B) (session : List A) (k : Nat) :
    (session.map f).take k = (session.take k).map f := by
  induction session generalizing k with
  | nil => simp
  | cons e later ih =>
    cases k with
    | zero => rfl
    | succ k => exact congrArg (f e :: ·) (ih k)   -- the first event is treated alike

theorem reverse_not_live :
    ¬ ∀ (session : List Nat) (k : Nat), (session.reverse).take k = (session.take k).reverse := by
  intro h
  have := h [1, 2] 1        -- says [2] = [1]
  simp at this
-- #endregion

-- #region paths
theorem layers_are_paths (x₁ x₂ a₁ a₂ b₁ b₂ u v : Int) :
    layered x₁ x₂ a₁ a₂ b₁ b₂ u v = overPaths x₁ x₂ a₁ a₂ b₁ b₂ u v := by
  unfold layered overPaths
  simp only [Int.mul_add, Int.mul_assoc, Int.add_assoc]
-- #endregion

-- #region one_moment
theorem one_moment (g a b c e : Int) (newton : c - b = b - a - g) :
    ((b + e) - a) * ((b + e) - a) + (c - (b + e)) * (c - (b + e)) - 2 * g * (b + e)
      = (b - a) * (b - a) + (c - b) * (c - b) - 2 * g * b + 2 * (e * e) := by
  grind
-- #endregion

-- #region least_action
/-- If only the start is shared, one more term appears. It contains the last deviation. -/
theorem compare (g : Int) (h h' : Nat → Int) (start : h' 0 = h 0) (n : Nat)
    (newton : Newton g h (n + 1)) :
    action2 g h' (n + 1) = action2 g h (n + 1) + wobble (fun k => h' k - h k) (n + 1)
      + 2 * (h' (n + 1) - h (n + 1)) * (h (n + 1) - h n) := by
  induction n with
  | zero => simp only [action2, wobble]; grind
  | succ n ih =>
    have before := ih (fun k hk => newton k (Nat.lt_succ_of_lt hk))
    -- the law at the last moment, solved for the newest height
    have here : h (n + 1 + 1) = 2 * h (n + 1) - h n - g := by
      have law : h (n + 1 + 1) - h (n + 1) = h (n + 1) - h n - g := newton n (Nat.lt_succ_self _)
      omega
    -- one more second, in each of the three sums
    have more (f : Nat → Int) : action2 g f (n + 1 + 1) = action2 g f (n + 1)
        + (f (n + 1 + 1) - f (n + 1)) * (f (n + 1 + 1) - f (n + 1)) - 2 * g * f (n + 1) := rfl
    have moreWobble (d : Nat → Int) : wobble d (n + 1 + 1) = wobble d (n + 1)
        + (d (n + 1 + 1) - d (n + 1)) * (d (n + 1 + 1) - d (n + 1)) := rfl
    rw [more h', more h, moreWobble, before, here]
    grind

theorem least_action (g : Int) (h h' : Nat → Int) (n : Nat) (newton : Newton g h (n + 1))
    (start : h' 0 = h 0) (finish : h' (n + 1) = h (n + 1)) :
    action2 g h (n + 1) ≤ action2 g h' (n + 1) := by
  have eq := compare g h h' start n newton
  have pos := wobble_nonneg (fun k => h' k - h k) (n + 1)
  rw [eq, finish]
  grind
-- #endregion

-- #region min_from_spec
theorem min_unique (a b m m' : Nat) (h : IsMin a b m) (h' : IsMin a b m') : m = m' := by
  have one : m ≤ m' := (h' m).mpr ((h m).mp (Nat.le_refl m))
  have two : m' ≤ m := (h m').mpr ((h' m').mp (Nat.le_refl m'))
  exact Nat.le_antisymm one two

theorem min_assoc (a b c ab bc l r : Nat) (hab : IsMin a b ab) (hbc : IsMin b c bc)
    (hl : IsMin ab c l) (hr : IsMin a bc r) : l = r := by
  refine min_unique ab c l r hl fun x => ?_
  -- being below r is being below a, b and c, and that is being below ab and c
  rw [hr x, hbc x, hab x, and_assoc]
-- #endregion

-- #region calls
theorem calls_eq : ∀ n, calls n + 1 = 2 * fib (n + 1)
  | 0     => rfl
  | 1     => rfl
  | n + 2 => by
    have one := calls_eq (n + 1)
    have two := calls_eq n
    simp only [calls, fib] at *
    omega
-- #endregion

end Cats.II.L1_1.Solutions
