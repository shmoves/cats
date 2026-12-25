/-
Lecture II 1.1: Declarative vs imperative approach. Small programs and a discrete model of a throw.
-/
namespace Cats.II.L1_1

/-! ## Composition, said and done -/

-- #region compose
/-- Declared: `f` is `g` after `h`. No variable, no order of steps. -/
def said {A B C : Type} (g : B → C) (h : A → B) : A → C := g ∘ h

/-- Commanded: take `x`, compute `y`, then return `g y`. -/
def done {A B C : Type} (g : B → C) (h : A → B) (x : A) : C := Id.run do
  let y := h x
  return g y

example {A B C : Type} (g : B → C) (h : A → B) : said g h = done g h := rfl
-- #endregion

/-! ## Factorial -/

-- #region fact
/-- Two equations that are true of the factorial. -/
def fact : Nat → Nat
  | 0     => 1
  | n + 1 => (n + 1) * fact n
-- #endregion

-- #region fact-loop
/-- Orders: keep a running product, multiply it by 1, 2, …, n. -/
def factLoop (n : Nat) : Nat := Id.run do
  let mut acc := 1
  for i in [0:n] do
    acc := acc * (i + 1)
  return acc
-- #endregion

-- #region fact-acc
/-- The accumulator as an argument. The recursive call is the last thing that happens. -/
def factAcc (acc : Nat) : Nat → Nat
  | 0     => acc
  | n + 1 => factAcc (acc * (n + 1)) n
-- #endregion

#guard fact 7 = 5040
#guard factLoop 7 = 5040
#guard factAcc 1 7 = 5040

/-! ## One problem on four rungs: the whole-number square root -/

-- #region is-root
/-- `r` is the largest number whose square is at most `n`. It is compared with every `s`. -/
def IsRoot (n r : Nat) : Prop :=
  r * r ≤ n ∧ ∀ s, s * s ≤ n → s ≤ r
-- #endregion

-- #region local-root
/-- Only `r` and its neighbour `r + 1` are looked at. -/
def LocalRoot (n r : Nat) : Prop :=
  r * r ≤ n ∧ n < (r + 1) * (r + 1)
-- #endregion

-- #region root-search
/-- Collect all candidates, keep the best. -/
def rootSearch (n : Nat) : Nat :=
  ((List.range (n + 1)).filter (fun s => s * s ≤ n)).foldl max 0
-- #endregion

-- #region root-rec
/-- The root of `n + 1` is the root of `n`, or one more. -/
def root : Nat → Nat
  | 0     => 0
  | n + 1 =>
    let r := root n
    if (r + 1) * (r + 1) ≤ n + 1 then r + 1 else r
-- #endregion

-- #region root-loop
/-- Take away 1, 3, 5, … from `n` as long as you can, and count how often it worked. -/
def rootLoop (n : Nat) : Nat := Id.run do
  let mut left := n
  let mut odd := 1
  let mut r := 0
  for _ in [0:n] do
    if odd ≤ left then
      left := left - odd
      odd := odd + 2
      r := r + 1
  return r
-- #endregion

#guard (List.range 200).all fun n => rootSearch n = root n ∧ rootLoop n = root n
#guard root 20 = 4

/-! ## Input as a list that is already there -/

-- #region events
inductive Event where
  | click
  | key (c : Char)

/-- Imperative: there is a state, and this handler runs whenever something happens. -/
def onEvent (count : Nat) : Event → Nat
  | .click => count + 1
  | .key _ => count

/-- Declarative: here is the whole session. How many clicks does it contain? -/
def clicks (session : List Event) : Nat :=
  (session.filter (fun e => e matches .click)).length

#guard clicks [.click, .key 'a', .click] = 2
#guard [Event.click, .key 'a', .click].foldl onEvent 0 = 2
-- #endregion

/-! ## A network of weighted sums -/

-- #region network
/-- Two inputs, two neurons in the middle, one output. Each line looks one layer back. -/
def layered (x₁ x₂ a₁ a₂ b₁ b₂ u v : Int) : Int :=
  let y := a₁ * x₁ + a₂ * x₂
  let z := b₁ * x₁ + b₂ * x₂
  u * y + v * z

/-- One term for each of the four paths from an input to the output. -/
def overPaths (x₁ x₂ a₁ a₂ b₁ b₂ u v : Int) : Int :=
  u * a₁ * x₁ + u * a₂ * x₂ + v * b₁ * x₁ + v * b₂ * x₂
-- #endregion

/-! ## A throw, one second at a time

`h k` is the height at second `k`, and `g` is the strength of gravity.
To avoid fractions we use twice the action. -/

-- #region action
/-- Twice the action of the first `n` seconds: (speed)² − 2 · g · height, added up. -/
def action2 (g : Int) (h : Nat → Int) : Nat → Int
  | 0     => 0
  | n + 1 => action2 g h n + (h (n + 1) - h n) * (h (n + 1) - h n) - 2 * g * h n
-- #endregion

-- #region newton
/-- The local law: at every moment inside the flight, the speed drops by `g`. -/
def Newton (g : Int) (h : Nat → Int) (n : Nat) : Prop :=
  ∀ k, k + 1 < n → h (k + 2) - h (k + 1) = h (k + 1) - h k - g
-- #endregion

-- #region throw
/-- The real throw: 0, 15, 20, 15, 0 metres, with `g = 10`. -/
def throw (k : Nat) : Int := 5 * k * (4 - k)

#guard (List.range 5).map throw = [0, 15, 20, 15, 0]
#guard action2 10 throw 4 = -500
-- #endregion

example : Newton 10 throw 4 := by
  intro k inside
  simp only [throw]
  grind

theorem square_nonneg (a : Int) : 0 ≤ a * a := by
  cases Int.le_total 0 a with
  | inl pos => exact Int.mul_nonneg pos pos
  | inr neg => exact Int.mul_nonneg_of_nonpos_of_nonpos neg neg

-- #region wobble
/-- What a deviation costs: twice the kinetic energy of the deviation itself. -/
def wobble (d : Nat → Int) : Nat → Int
  | 0     => 0
  | n + 1 => wobble d n + (d (n + 1) - d n) * (d (n + 1) - d n)
-- #endregion

theorem wobble_nonneg (d : Nat → Int) : ∀ n, 0 ≤ wobble d n
  | 0     => Int.le_refl 0
  | n + 1 => Int.add_nonneg (wobble_nonneg d n) (square_nonneg _)

/-! ## The smaller of two numbers, by what it is good for -/

-- #region is-min
/-- `m` is the product of `a` and `b` in the order `≤`: being below `m` is being below both. -/
def IsMin (a b m : Nat) : Prop :=
  ∀ x, x ≤ m ↔ x ≤ a ∧ x ≤ b
-- #endregion

-- #region slow-fib
/-- Three true equations about the Fibonacci numbers. -/
def fib : Nat → Nat
  | 0     => 0
  | 1     => 1
  | n + 2 => fib (n + 1) + fib n

/-- How many calls of `fib` it takes to follow the equations literally. -/
def calls : Nat → Nat
  | 0     => 1
  | 1     => 1
  | n + 2 => calls (n + 1) + calls n + 1

/-- Two numbers of state, updated `n` times. -/
def fibLoop (n : Nat) : Nat := Id.run do
  let mut a := 0
  let mut b := 1
  for _ in [0:n] do
    (a, b) := (b, a + b)
  return a

#guard (List.range 20).all fun n => fibLoop n = fib n
#guard calls 20 = 21891
-- #endregion

end Cats.II.L1_1
