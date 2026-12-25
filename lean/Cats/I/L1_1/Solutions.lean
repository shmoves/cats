/-
Lecture 1.1: SOLUTIONS. Spoilers! Work in `Exercises.lean` first.
-/
import Cats.I.L1_1.Defs
namespace Cats.I.L1_1.Solutions
open Cats.I.L1_1

-- #region sum_acc
theorem sumAcc_eq (xs : List Nat) (total : Nat) :
    sumAcc total xs = total + sum xs := by
  induction xs generalizing total with
  | nil => rfl                       -- nothing left: both sides are `total`
  | cons x xs ih =>
    -- ih : ∀ total, sumAcc total xs = total + sum xs
    calc sumAcc total (x :: xs)
        = sumAcc (total + x) xs := rfl
      _ = (total + x) + sum xs  := ih (total + x)
      _ = total + (x + sum xs)  := Nat.add_assoc ..

/-- The loop starts at 0, so it computes the declared sum. -/
theorem loop_correct (xs : List Nat) : sumAcc 0 xs = sum xs := by
  rw [sumAcc_eq, Nat.zero_add]
-- #endregion

-- #region counters_agree
theorem read_after (c : Counter) (h : c.Lawful) (n : Nat) :
    c.read (c.after n) = n := by
  induction n with
  | zero => exact h.read_new
  | succ n ih =>
    calc c.read (c.tick (c.after n))
        = c.read (c.after n) + 1 := h.read_tick _
      _ = n + 1                  := by rw [ih]

/-- So no user can tell two lawful counters apart by ticking and reading. -/
theorem counters_agree (c d : Counter) (hc : c.Lawful) (hd : d.Lawful) (n : Nat) :
    c.read (c.after n) = d.read (d.after n) := by
  rw [read_after c hc, read_after d hd]
-- #endregion

-- #region no_barber
theorem no_barber {Person : Type} (shaves : Person → Person → Prop) :
    ¬ ∃ b, ∀ p, shaves b p ↔ ¬ shaves p p := by
  intro ⟨b, h⟩
  have self : shaves b b ↔ ¬ shaves b b := h b      -- the barber is a person too
  have no : ¬ shaves b b := fun yes => self.mp yes yes
  exact no (self.mpr no)

/-- With "only" in place of "all and only", such a barber can exist, and even have a customer. -/
theorem only_barber : ∃ (Person : Type) (shaves : Person → Person → Prop) (b : Person),
    (∀ p, shaves b p → ¬ shaves p p) ∧ (∃ p, shaves b p) := by
  -- two people; `true` is the barber and shaves `false`, and nobody else is shaved
  refine ⟨Bool, fun x y => x = true ∧ y = false, true, ?_, ?_⟩
  · intro p ⟨_, hp⟩ ⟨hp', _⟩
    rw [hp] at hp'
    exact Bool.noConfusion hp'
  · exact ⟨false, rfl, rfl⟩
-- #endregion

-- #region swap
def swapProgram {A B : Type} : A × B → B × A :=
  fun p => ⟨p.2, p.1⟩

theorem swapProof {P Q : Prop} : P ∧ Q → Q ∧ P :=
  fun p => ⟨p.2, p.1⟩
-- #endregion

-- #region curry
def oneByOneProgram {A B C : Type} : (A × B → C) → (A → B → C) :=
  fun f a b => f ⟨a, b⟩

theorem oneByOneProof {P Q R : Prop} : (P ∧ Q → R) → (P → Q → R) :=
  fun f a b => f ⟨a, b⟩
-- #endregion

-- #region chop
theorem chop {A : Type} (op : A → A → A) (e : A)
    (assoc : ∀ a b c, op (op a b) c = op a (op b c))
    (left_id : ∀ a, op e a = a) (xs ys : List A) :
    combine op e (xs ++ ys) = op (combine op e xs) (combine op e ys) := by
  induction xs with
  | nil => exact (left_id _).symm
  | cons x xs ih =>
    calc combine op e (x :: xs ++ ys)
        = op x (combine op e (xs ++ ys))                   := rfl
      _ = op x (op (combine op e xs) (combine op e ys))    := by rw [ih]
      _ = op (op x (combine op e xs)) (combine op e ys)    := (assoc ..).symm
-- #endregion

-- #region chop_uses
/-- The same theorem, used for numbers, for strings and for functions. -/
example (xs ys : List Nat) :
    combine (· + ·) 0 (xs ++ ys) = combine (· + ·) 0 xs + combine (· + ·) 0 ys :=
  chop _ _ Nat.add_assoc Nat.zero_add xs ys

example (xs ys : List String) :
    combine (· ++ ·) "" (xs ++ ys) = combine (· ++ ·) "" xs ++ combine (· ++ ·) "" ys :=
  chop _ _ (fun _ _ _ => String.append_assoc) (fun _ => String.empty_append) xs ys

example (fs gs : List (Nat → Nat)) :
    combine (· ∘ ·) id (fs ++ gs) = combine (· ∘ ·) id fs ∘ combine (· ∘ ·) id gs :=
  chop _ _ (fun _ _ _ => rfl) (fun _ => rfl) fs gs

/-- Subtraction has no such luck. -/
example : combine (fun a b : Int => a - b) 0 [5, 3, 1] = 3 := by decide
example : combine (fun a b : Int => a - b) 0 [5] - combine (fun a b : Int => a - b) 0 [3, 1] = 3 := by decide
example : combine (fun a b : Int => a - b) 0 ([5, 3] ++ [1]) = 3 := by decide
example : combine (fun a b : Int => a - b) 0 [5, 3] - combine (fun a b : Int => a - b) 0 [1] = 1 := by decide
-- #endregion

-- #region move_all
def moveAllFixed (src dst : IO.Ref Nat) : IO Unit := do
  let amount ← src.get
  src.set 0
  dst.set ((← dst.get) + amount)
-- #endregion

/-- info: 10 -/
#guard_msgs in
#eval show IO Nat from do
  let x ← IO.mkRef 10
  moveAllFixed x x
  x.get

-- #region lawful_examples
example : byNumber.Lawful := ⟨rfl, fun _ => rfl⟩
example : byTally.Lawful  := ⟨rfl, fun _ => rfl⟩
-- #endregion

/-- "Russell's set": the same theorem as `no_barber`, with "x contains y" for "x shaves y". -/
example {Coll : Type} (contains : Coll → Coll → Prop) :
    ¬ ∃ r, ∀ x, contains r x ↔ ¬ contains x x :=
  no_barber contains

-- #region average
/-- Sum and count together do combine. -/
def summary (xs : List Nat) : Nat × Nat := (sum xs, count xs)

theorem summary_append (xs ys : List Nat) :
    summary (xs ++ ys) =
      ((summary xs).1 + (summary ys).1, (summary xs).2 + (summary ys).2) := by
  have hs : sum (xs ++ ys) = sum xs + sum ys := by
    induction xs with
    | nil => exact (Nat.zero_add _).symm
    | cons x xs ih =>
      calc x + sum (xs ++ ys)
          = x + (sum xs + sum ys) := by rw [ih]
        _ = (x + sum xs) + sum ys := (Nat.add_assoc ..).symm
  have hc : count (xs ++ ys) = count xs + count ys := List.length_append
  exact Prod.ext hs hc
-- #endregion

end Cats.I.L1_1.Solutions
