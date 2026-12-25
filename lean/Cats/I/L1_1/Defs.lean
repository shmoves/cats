/-
Lecture 1.1: Motivation and philosophy. Small programs behind the big claims.
-/
import Cats.Category
namespace Cats.I.L1_1

/-! ## Imperative and declarative -/

-- #region sum-loop
/-- Imperative: a variable, a loop, and commands that change the variable. -/
def sumLoop (xs : List Nat) : Nat := Id.run do
  let mut total := 0
  for x in xs do
    total := total + x
  return total
-- #endregion

-- #region sum-decl
/-- Declarative: two equations saying what the sum of a list is. -/
def sum : List Nat → Nat
  | []      => 0
  | x :: xs => x + sum xs
-- #endregion

#guard sumLoop [3, 1, 4] = 8
#guard sum [3, 1, 4] = 8

-- #region sum-acc
/-- The loop with its variable made visible: `total` is now an ordinary argument. -/
def sumAcc (total : Nat) : List Nat → Nat
  | []      => total
  | x :: xs => sumAcc (total + x) xs
-- #endregion

/-! ## Building blocks -/

-- #region blocks
def evens   : List Nat → List Nat := List.filter (fun n => n % 2 = 0)
def squares : List Nat → List Nat := List.map (fun n => n * n)
def count   : List Nat → Nat      := List.length

def sumOfEvenSquares : List Nat → Nat := sum ∘ squares ∘ evens
def howManyEvens     : List Nat → Nat := count ∘ evens

example : sumOfEvenSquares [1, 2, 3, 4] = 20 := by decide
example : howManyEvens [1, 2, 3, 4] = 2 := by decide
-- #endregion

/-! ## Abstraction, first kind: the code does not know the type -/

-- #region generic-before
def lengthNat : List Nat → Nat
  | []      => 0
  | _ :: xs => 1 + lengthNat xs

def lengthBool : List Bool → Nat
  | []      => 0
  | _ :: xs => 1 + lengthBool xs
-- #endregion

-- #region generic-after
def length {A : Type} : List A → Nat
  | []      => 0
  | _ :: xs => 1 + length xs
-- #endregion

#guard length [true, false] = 2

/-! ## Abstraction, second kind: the user does not know the implementation -/

-- #region counter
/-- The interface: some type of states, and three operations on it. -/
structure Counter where
  State : Type
  new   : State
  tick  : State → State
  read  : State → Nat

/-- A counter that stores a number. -/
def byNumber : Counter where
  State  := Nat
  new    := 0
  tick n := n + 1
  read n := n

/-- A counter that stores a list of tally marks. -/
def byTally : Counter where
  State      := List Unit
  new        := []
  tick marks := () :: marks
  read marks := marks.length

/-- A user of the interface. It cannot see what `State` is. -/
def threeTicks (c : Counter) : Nat :=
  c.read (c.tick (c.tick (c.tick c.new)))

example : threeTicks byNumber = 3 := rfl
example : threeTicks byTally  = 3 := rfl
-- #endregion

-- #region lawful
/-- What we expect of a counter, beyond having operations of the right types. -/
structure Counter.Lawful (c : Counter) : Prop where
  read_new  : c.read c.new = 0
  read_tick : ∀ s, c.read (c.tick s) = c.read s + 1

/-- The state after `n` ticks. -/
def Counter.after (c : Counter) : Nat → c.State
  | 0     => c.new
  | n + 1 => c.tick (c.after n)
-- #endregion

/-- Has the right types, but is no counter. -/
def stuck : Counter where
  State  := Unit
  new    := ()
  tick _ := ()
  read _ := 0

#guard threeTicks stuck = 0

/-! ## Shared mutable state -/

-- #region bump
/-- Add one to a shared cell: read it, then write it back. -/
def bump (cell : IO.Ref Nat) : IO Unit := do
  let n ← cell.get
  cell.set (n + 1)

/-- Two threads, each bumping the same cell `times` times. -/
def twoThreads (times : Nat) : IO Nat := do
  let cell ← IO.mkRef 0
  let work : IO Unit := do
    for _ in [0:times] do
      bump cell
  let a ← IO.asTask work
  let b ← IO.asTask work
  IO.ofExcept (← IO.wait a)
  IO.ofExcept (← IO.wait b)
  cell.get
-- #endregion

-- #region schedule
/-- The shared cell, and what each thread remembers privately. -/
structure World where
  cell : Nat
  a    : Nat
  b    : Nat

inductive Step where
  | readA | writeA | readB | writeB

def step (w : World) : Step → World
  | .readA  => { w with a := w.cell }
  | .writeA => { w with cell := w.a + 1 }
  | .readB  => { w with b := w.cell }
  | .writeB => { w with cell := w.b + 1 }

/-- Carry out a schedule from an all-zero start and look at the cell. -/
def outcome (schedule : List Step) : Nat :=
  (schedule.foldl step ⟨0, 0, 0⟩).cell

open Step in
example : outcome [readA, writeA, readB, writeB] = 2 := rfl
open Step in
example : outcome [readA, readB, writeA, writeB] = 1 := rfl
-- #endregion

-- #region move-all
/-- Move everything from `src` to `dst`: add it to `dst`, then empty `src`. -/
def moveAll (src dst : IO.Ref Nat) : IO Unit := do
  dst.set ((← dst.get) + (← src.get))
  src.set 0
-- #endregion

def moveTwoCells : IO (Nat × Nat) := do
  let x ← IO.mkRef 10
  let y ← IO.mkRef 5
  moveAll x y
  return (← x.get, ← y.get)

def moveSameCell : IO Nat := do
  let x ← IO.mkRef 10
  moveAll x x
  x.get

/-- info: (0, 15) -/
#guard_msgs in #eval moveTwoCells
/-- info: 0 -/
#guard_msgs in #eval moveSameCell

-- #region move-all-pure
/-- The same idea on values: two amounts in, two amounts out. -/
def moveAllPure (src dst : Nat) : Nat × Nat := (0, dst + src)
-- #endregion

/-! ## Layers of types -/

-- #region layers
example : Type 1 := Type      -- `Type` is a member of the next layer up
example : Type 2 := Type 1    -- and that one of the next
-- #endregion

/-! ## Proofs and programs -/

-- #region chain
/-- A program: from a function A → B and a function B → C, make a function A → C. -/
def chainPrograms {A B C : Type} (f : A → B) (g : B → C) : A → C :=
  fun x => g (f x)

/-- A proof: if P implies Q and Q implies R, then P implies R. -/
theorem chainProofs {P Q R : Prop} (f : P → Q) (g : Q → R) : P → R :=
  fun x => g (f x)
-- #endregion

/-! ## Chopping a problem into pieces -/

-- #region combine
/-- Combine all entries of a list with `op`, starting from `e`. -/
def combine {A : Type} (op : A → A → A) (e : A) : List A → A
  | []      => e
  | x :: xs => op x (combine op e xs)
-- #endregion

#guard combine (· + ·) 0 [1, 2, 3] = 6
#guard combine (· ++ ·) "" ["ab", "c"] = "abc"

end Cats.I.L1_1
