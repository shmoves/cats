/-
Lecture II 8.2: Catamorphisms and anamorphisms. Definitions used by the chapter and the exercises.
-/
import Cats.Algebra
import Cats.I.L2_1.Defs
import Cats.II.L8_1.Defs
namespace Cats.II.L8_2
open Cats
open Cats.II.L8_1 (IsInitial Expr ExprF exprF peel evalWith valueOf textOf depthOf shape Tree tree runTree tree_initial)

universe u v

/-! ## Natural numbers -/

-- #region nat-functor
/-- One layer of a number: nothing, or one step on top of `x`. -/
inductive NatF (X : Type) where
  | zero : NatF X
  | succ (x : X) : NatF X

def natF : Functor Type Type where
  obj X := NatF X
  map f
    | .zero   => .zero
    | .succ x => .succ (f x)
  map_id _ := by funext t; cases t <;> rfl
  map_comp _ _ := by funext t; cases t <;> rfl
-- #endregion

-- #region nat-algebra
/-- An algebra of `natF` is a start and a step, packed into one function. -/
def startStep {A : Type} (start : A) (step : A → A) : NatF A → A
  | .zero   => start
  | .succ a => step a

/-- The numbers themselves: start at 0, step to the successor. -/
def natIn : NatF Nat → Nat := startStep 0 (· + 1)
-- #endregion

-- #region nat-cata
/-- One recursion for all algebras of `natF`. -/
def cataNat {A : Type} (alg : NatF A → A) : Nat → A
  | 0     => alg .zero
  | n + 1 => alg (.succ (cataNat alg n))
-- #endregion

-- #region nat-values
example : cataNat (startStep 0 (· + 2)) 3 = 6 := rfl          -- double it
example : cataNat (startStep 1 (· * 2)) 3 = 8 := rfl          -- power of 2
example : cataNat (startStep true (fun b => !b)) 3 = false := rfl   -- is it even?
example : cataNat (startStep "" (· ++ "|")) 3 = "|||" := rfl  -- tally marks
-- #endregion

-- #region nat-initial
abbrev natAlg : Algebra natF := ⟨Nat, natIn⟩

theorem nat_initial : IsInitial natAlg where
  exist A := ⟨{ arrow := cataNat A.act, comm := by funext t; cases t <;> rfl }⟩
  unique A g h := by
    apply Algebra.Hom.ext
    funext n
    induction n with
    | zero => exact (congrFun g.comm .zero).trans (congrFun h.comm .zero).symm
    | succ n ih =>
      calc g.arrow (n + 1)
        _ = A.act (.succ (g.arrow n)) := congrFun g.comm (.succ n)
        _ = A.act (.succ (h.arrow n)) := by rw [ih]
        _ = h.arrow (n + 1) := (congrFun h.comm (.succ n)).symm
-- #endregion

/-! ## Expressions -/

-- #region expr-cata
/-- The formula from the square. `evalWith A` is the catamorphism of the algebra `A`. -/
theorem cata_formula (A : Algebra exprF) (t : Expr) :
    evalWith A t = A.act (exprF.map (evalWith A) (peel t)) := by
  cases t <;> rfl
-- #endregion

-- #region expr-algebras
/-- (2 + 3) * 4 -/
def sample : Expr := .mul (.add (.num 2) (.num 3)) (.num 4)

example : evalWith ⟨Nat, valueOf⟩ sample = 20 := rfl
example : evalWith ⟨Nat, depthOf⟩ sample = 3 := rfl
example : evalWith ⟨String, textOf⟩ sample = "((2 + 3) * 4)" := by decide
-- #endregion

/-! ## Fibonacci -/

-- #region fib
def fib : Nat → Nat
  | 0     => 0
  | 1     => 1
  | n + 2 => fib (n + 1) + fib n
-- #endregion

-- #region fib-impossible
/-- No algebra with the carrier `Nat` computes the Fibonacci numbers. -/
theorem fib_not_cata (alg : NatF Nat → Nat) : cataNat alg ≠ fib := by
  intro h
  have two   : alg (.succ (cataNat alg 1)) = 1 := congrFun h 2
  have three : alg (.succ (cataNat alg 2)) = 2 := congrFun h 3
  rw [h] at two three
  -- two : alg (.succ 1) = 1, and three : alg (.succ 1) = 2
  exact absurd (two.symm.trans three) (by decide)
-- #endregion

-- #region fib-pair
/-- The carrier is a pair: this number, and the next one. -/
def fibAlg : NatF (Nat × Nat) → Nat × Nat
  | .zero        => (0, 1)
  | .succ (a, b) => (b, a + b)

theorem fib_pair (n : Nat) : cataNat fibAlg n = (fib n, fib (n + 1)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    calc cataNat fibAlg (n + 1)
      _ = fibAlg (.succ (cataNat fibAlg n)) := rfl
      _ = fibAlg (.succ (fib n, fib (n + 1))) := by rw [ih]
      _ = (fib (n + 1), fib n + fib (n + 1)) := rfl
      _ = (fib (n + 1), fib (n + 2)) := by rw [Nat.add_comm (fib n)]; rfl
-- #endregion

/-! ## Lists -/

-- #region list-functor
/-- One layer of a list with entries from `E`: the end, or an entry in front of `x`. -/
inductive ListF (E X : Type) where
  | nil : ListF E X
  | cons (e : E) (x : X) : ListF E X

def listF (E : Type) : Functor Type Type where
  obj X := ListF E X
  map f
    | .nil      => .nil
    | .cons e x => .cons e (f x)
  map_id _ := by funext t; cases t <;> rfl
  map_comp _ _ := by funext t; cases t <;> rfl
-- #endregion

-- #region list-cata
def cataList {E A : Type} (alg : ListF E A → A) : List E → A
  | []      => alg .nil
  | e :: es => alg (.cons e (cataList alg es))

/-- `foldr` takes the two halves of an algebra as two arguments. -/
theorem cata_eq_foldr {E A : Type} (alg : ListF E A → A) (es : List E) :
    cataList alg es = es.foldr (fun e a => alg (.cons e a)) (alg .nil) := by
  induction es with
  | nil => rfl
  | cons e es ih => exact congrArg (fun a => alg (.cons e a)) ih
-- #endregion

-- #region list-initial
abbrev listAlg (E : Type) : Algebra (listF E) where
  carrier := List E
  act
    | .nil       => []
    | .cons e es => e :: es

theorem list_initial (E : Type) : IsInitial (listAlg E) where
  exist A := ⟨{ arrow := cataList A.act, comm := by funext t; cases t <;> rfl }⟩
  unique A g h := by
    apply Algebra.Hom.ext
    funext es
    induction es with
    | nil => exact (congrFun g.comm .nil).trans (congrFun h.comm .nil).symm
    | cons e es ih =>
      calc g.arrow (e :: es)
        _ = A.act (.cons e (g.arrow es)) := congrFun g.comm (.cons e es)
        _ = A.act (.cons e (h.arrow es)) := by rw [ih]
        _ = h.arrow (e :: es) := (congrFun h.comm (.cons e es)).symm
-- #endregion

-- #region list-algebras
def lengthAlg {E : Type} : ListF E Nat → Nat
  | .nil      => 0
  | .cons _ n => n + 1

def sumAlg : ListF Nat Nat → Nat
  | .nil      => 0
  | .cons e s => e + s

example : cataList lengthAlg ['a', 'b', 'c'] = 3 := rfl
example : cataList sumAlg [5, 1, 4] = 10 := rfl
-- #endregion

-- #region monoid-to-algebra
/-- A monoid with a value `q e` for each entry gives an algebra. The laws are not used. -/
def ofMonoid {E N : Type} (mul : N → N → N) (one : N) (q : E → N) : ListF E N → N
  | .nil      => one
  | .cons e n => mul (q e) n

/-- With the laws, its catamorphism respects joining: it is the homomorphism of II 3.2. -/
theorem cata_append {E N : Type} (mul : N → N → N) (one : N) (q : E → N)
    (one_mul : ∀ a, mul one a = a) (assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c))
    (xs ys : List E) :
    cataList (ofMonoid mul one q) (xs ++ ys)
      = mul (cataList (ofMonoid mul one q) xs) (cataList (ofMonoid mul one q) ys) := by
  induction xs with
  | nil => exact (one_mul _).symm
  | cons x xs ih => exact (congrArg (mul (q x)) ih).trans (assoc _ _ _).symm
-- #endregion

-- #region algebra-to-monoid
/-- The other way: the functions `A → A` with composition are a monoid.
Send each entry to its step, compose, and apply the result to the start. -/
theorem cata_from_monoid {E A : Type} (alg : ListF E A → A) (es : List E) :
    cataList alg es
      = cataList (ofMonoid (fun f g => f ∘ g) id (fun e a => alg (.cons e a))) es (alg .nil) := by
  induction es with
  | nil => rfl
  | cons e es ih => exact congrArg (fun a => alg (.cons e a)) ih
-- #endregion

-- #region binary
/-- Read a list of bits as a number, the ones place first: `[1, 0, 1]` is 1 + 2 * (0 + 2 * 1). -/
def binaryAlg : ListF Nat Nat → Nat
  | .nil      => 0
  | .cons b n => b + 2 * n

/-- No operation whatsoever on `Nat` turns joining lists into combining their values. -/
theorem binary_not_hom (op : Nat → Nat → Nat) :
    ¬ ∀ xs ys, cataList binaryAlg (xs ++ ys) = op (cataList binaryAlg xs) (cataList binaryAlg ys) := by
  intro h
  have one : 1 = op 0 1 := h [] [1]     -- the value of [1]
  have two : 2 = op 0 1 := h [0] [1]    -- the value of [0, 1]
  exact absurd (one.trans two.symm) (by decide)
-- #endregion

/-! ## Fusion -/

-- #region fusion
/-- If `h` is an arrow of algebras, then it can be absorbed into the catamorphism. -/
theorem fusion {C : Type u} [Category.{u, v} C] {F : Functor C C} {I : Algebra F}
    (init : IsInitial I) {A B : Algebra F} (cataA : I ⟶ A) (cataB : I ⟶ B) (h : A ⟶ B) :
    h ⊚ cataA = cataB :=
  init.unique B _ _
-- #endregion

-- #region fusion-list
/-- The same for lists, with the condition written out for one layer. -/
theorem fusion_list {E A B : Type} {algA : ListF E A → A} {algB : ListF E B → B} (h : A → B)
    (nil : h (algA .nil) = algB .nil)
    (cons : ∀ e a, h (algA (.cons e a)) = algB (.cons e (h a))) (es : List E) :
    h (cataList algA es) = cataList algB es := by
  let A' : Algebra (listF E) := ⟨A, algA⟩
  let B' : Algebra (listF E) := ⟨B, algB⟩
  let cataA : listAlg E ⟶ A' := ⟨cataList algA, by funext t; cases t <;> rfl⟩
  let cataB : listAlg E ⟶ B' := ⟨cataList algB, by funext t; cases t <;> rfl⟩
  let h' : A' ⟶ B' := ⟨h, by funext t; cases t with | nil => exact nil | cons e a => exact cons e a⟩
  exact congrFun (congrArg Algebra.Hom.arrow (fusion (list_initial E) cataA cataB h')) es
-- #endregion

-- #region fusion-square
/-- Square every entry: a catamorphism that builds a new list. -/
def squaresAlg : ListF Nat (List Nat) → List Nat
  | .nil       => []
  | .cons e es => e * e :: es

/-- Square and add at once. No list is built. -/
def sumSquaresAlg : ListF Nat Nat → Nat
  | .nil      => 0
  | .cons e s => e * e + s

theorem sum_squares (es : List Nat) :
    cataList sumAlg (cataList squaresAlg es) = cataList sumSquaresAlg es :=
  fusion_list (cataList sumAlg) rfl (fun _ _ => rfl) es
-- #endregion

-- #region fusion-cost
/-- A result together with the number of list cells opened and built on the way. -/
structure Cost (A : Type) where
  result : A
  opened : Nat
  built  : Nat
deriving Repr, DecidableEq

def countSquares : List Nat → Cost (List Nat)
  | []      => ⟨[], 0, 0⟩
  | e :: es => let c := countSquares es; ⟨e * e :: c.result, c.opened + 1, c.built + 1⟩

def countSum : List Nat → Cost Nat
  | []      => ⟨0, 0, 0⟩
  | e :: es => let c := countSum es; ⟨e + c.result, c.opened + 1, c.built⟩

def countSumSquares : List Nat → Cost Nat
  | []      => ⟨0, 0, 0⟩
  | e :: es => let c := countSumSquares es; ⟨e * e + c.result, c.opened + 1, c.built⟩

/-- First one pass, then the other. -/
def twoPasses (es : List Nat) : Cost Nat :=
  let c := countSquares es
  let d := countSum c.result
  ⟨d.result, c.opened + d.opened, c.built + d.built⟩

example : twoPasses (List.range 100)       = ⟨328350, 200, 100⟩ := by decide
example : countSumSquares (List.range 100) = ⟨328350, 100, 0⟩ := by decide
-- #endregion

/-! ## Coalgebras -/

-- #region is-terminal
/-- `T` is terminal: an arrow from every object, and never two. -/
structure IsTerminal {Obj : Type u} [Category.{u, v} Obj] (T : Obj) : Prop where
  exist  : ∀ X : Obj, Nonempty (X ⟶ T)
  unique : ∀ (X : Obj) (g h : X ⟶ T), g = h
-- #endregion

-- #region stream
/-- One layer of a stream: an entry, and `x` for the rest. There is no way to stop. -/
def streamF (E : Type) : Functor Type Type where
  obj X := E × X
  map f t := (t.1, f t.2)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- A stream is given by the rule for its entries, as in II 4.1. -/
def Stream (E : Type) : Type := Nat → E

/-- Open one layer: the head, and the tail. -/
def Stream.out {E : Type} (s : Stream E) : E × Stream E := (s 0, fun n => s (n + 1))

abbrev streamCo (E : Type) : Coalgebra (streamF E) := ⟨Stream E, Stream.out⟩
-- #endregion

-- #region stream-ana
/-- Entry `n`: let the machine make `n` steps, then look at what it puts out. -/
def anaStream {E X : Type} (c : X → E × X) (x : X) : Stream E
  | 0     => (c x).1
  | n + 1 => anaStream c (c x).2 n
-- #endregion

-- #region stream-terminal
theorem stream_terminal (E : Type) : IsTerminal (streamCo E) where
  exist A := ⟨{ arrow := anaStream A.coact, comm := rfl }⟩
  unique A g h := by
    apply Coalgebra.Hom.ext
    funext x n
    have head (k : A ⟶ streamCo E) (y : A.carrier) :
        k.arrow y 0 = (A.coact y).1 := congrArg Prod.fst (congrFun k.comm y)
    have tail (k : A ⟶ streamCo E) (y : A.carrier) (n : Nat) :
        k.arrow y (n + 1) = k.arrow (A.coact y).2 n :=
      congrFun (congrArg Prod.snd (congrFun k.comm y)) n
    induction n generalizing x with
    | zero => exact (head g x).trans (head h x).symm
    | succ n ih => exact (tail g x n).trans ((ih _).trans (tail h x n).symm)
-- #endregion

-- #region stream-machines
def Stream.take {E : Type} (s : Stream E) (n : Nat) : List E := (List.range n).map s

/-- The seed is a number. Put out its square, and go on with the next number. -/
def squares : Nat → Nat × Nat := fun n => (n * n, n + 1)

example : (anaStream squares 0).take 5 = [0, 1, 4, 9, 16] := by decide
example : (anaStream squares 7).take 3 = [49, 64, 81] := by decide
-- #endregion

-- #region primes
/-- The seed: the next number to look at, and the primes found so far.
Each step answers for one number, so the machine never searches without an answer. -/
def primeStep : Nat × List Nat → Option Nat × (Nat × List Nat) := fun (n, found) =>
  if found.any (fun p => n % p == 0) then (none, (n + 1, found))
  else (some n, (n + 1, found ++ [n]))

example : (anaStream primeStep (2, [])).take 9
    = [some 2, some 3, none, some 5, none, some 7, none, none, none] := by decide
-- #endregion

-- #region sieve
/-- The finite sieve as a coalgebra of `listF Nat`: put out the first number, cross out its multiples. -/
def sieveStep : List Nat → ListF Nat (List Nat)
  | []      => .nil
  | p :: ns => .cons p (ns.filter (fun n => n % p != 0))
-- #endregion

-- #region language
/-- A machine that reads letters: a state says whether it accepts, and where each letter leads.
Its behaviour is a language: for each word, yes or no. -/
def language {L X : Type} (c : X → Bool × (L → X)) (x : X) : List L → Bool
  | []      => (c x).1
  | l :: ls => language c ((c x).2 l) ls
-- #endregion

-- #region language-values
/-- Two states. The state says whether the number of `true`s read so far is even. -/
def evenTrue : Bool → Bool × (Bool → Bool) := fun even => (even, fun l => if l then !even else even)

example : language evenTrue true [true, false, true] = true := rfl
example : language evenTrue true [true, false] = false := rfl
-- #endregion

/-! ## Finite or endless -/

-- #region colist
/-- A list that may be endless. `entry n = none` means "it has ended before place `n`",
and a list that has ended stays ended. -/
structure CoList (E : Type) where
  entry : Nat → Option E
  ended : ∀ n, entry n = none → entry (n + 1) = none
-- #endregion

theorem CoList.ext {E : Type} {s t : CoList E} (h : ∀ n, s.entry n = t.entry n) : s = t := by
  cases s; cases t
  cases (funext h : _ = _)
  rfl

-- #region colist-out
def CoList.tail {E : Type} (s : CoList E) : CoList E :=
  ⟨fun n => s.entry (n + 1), fun n => s.ended (n + 1)⟩

/-- Open one layer. One look at place 0 decides whether there is an entry. -/
def CoList.out {E : Type} (s : CoList E) : ListF E (CoList E) :=
  match s.entry 0 with
  | none   => .nil
  | some e => .cons e s.tail
-- #endregion

-- #region colist-ana
/-- The entry at place `n` of the list that the machine `c` produces from the seed `x`. -/
def run {E X : Type} (c : X → ListF E X) : X → Nat → Option E
  | x, 0     => match c x with
    | .nil      => none
    | .cons e _ => some e
  | x, n + 1 => match c x with
    | .nil      => none
    | .cons _ y => run c y n
-- #endregion

theorem run_ended {E X : Type} (c : X → ListF E X) (n : Nat) (x : X) :
    run c x n = none → run c x (n + 1) = none := by
  induction n generalizing x with
  | zero =>
    intro h
    simp only [run] at *
    cases hc : c x with
    | nil => rfl
    | cons e y => rw [hc] at h; cases h
  | succ n ih =>
    intro h
    rw [run] at h ⊢
    cases hc : c x with
    | nil => rfl
    | cons e y => rw [hc] at h; exact ih y h

-- #region colist-ana2
def anaList {E X : Type} (c : X → ListF E X) (x : X) : CoList E :=
  ⟨run c x, fun n => run_ended c n x⟩
-- #endregion

theorem CoList.all_ended {E : Type} (s : CoList E) (h : s.entry 0 = none) (n : Nat) :
    s.entry n = none := by
  induction n with
  | zero => exact h
  | succ n ih => exact s.ended n ih

theorem CoList.out_nil {E : Type} {s : CoList E} (h : s.out = .nil) (n : Nat) : s.entry n = none := by
  apply s.all_ended
  unfold CoList.out at h
  cases hs : s.entry 0 with
  | none => rfl
  | some e => rw [hs] at h; cases h

theorem CoList.out_cons {E : Type} {s t : CoList E} {e : E} (h : s.out = .cons e t) :
    s.entry 0 = some e ∧ s.tail = t := by
  unfold CoList.out at h
  cases hs : s.entry 0 with
  | none => rw [hs] at h; cases h
  | some e' => rw [hs] at h; cases h; exact ⟨rfl, rfl⟩

theorem anaList_out {E X : Type} (c : X → ListF E X) (x : X) :
    (anaList c x).out = (listF E).map (anaList c) (c x) := by
  unfold CoList.out
  cases hc : c x with
  | nil =>
    have : (anaList c x).entry 0 = none := by simp only [anaList, run, hc]
    rw [this]; rfl
  | cons e y =>
    have h0 : (anaList c x).entry 0 = some e := by simp only [anaList, run, hc]
    have ht : (anaList c x).tail = anaList c y := by
      apply CoList.ext; intro n
      show run c x (n + 1) = run c y n
      simp only [run, hc]
    rw [h0, ht]; rfl

abbrev colistCo (E : Type) : Coalgebra (listF E) := ⟨CoList E, CoList.out⟩

/-- The lists that may be endless are the terminal coalgebra of `listF E`. -/
theorem colist_terminal (E : Type) : IsTerminal (colistCo E) where
  exist A := ⟨{ arrow := anaList A.coact, comm := funext (anaList_out A.coact) }⟩
  unique A g h := by
    apply Coalgebra.Hom.ext
    funext x
    apply CoList.ext
    intro n
    induction n generalizing x with
    | zero =>
      have hg : (g.arrow x).out = (listF E).map g.arrow (A.coact x) := congrFun g.comm x
      have hh : (h.arrow x).out = (listF E).map h.arrow (A.coact x) := congrFun h.comm x
      cases hc : A.coact x with
      | nil => rw [hc] at hg hh; rw [CoList.out_nil hg, CoList.out_nil hh]
      | cons e y => rw [hc] at hg hh; rw [(CoList.out_cons hg).1, (CoList.out_cons hh).1]
    | succ n ih =>
      have hg : (g.arrow x).out = (listF E).map g.arrow (A.coact x) := congrFun g.comm x
      have hh : (h.arrow x).out = (listF E).map h.arrow (A.coact x) := congrFun h.comm x
      cases hc : A.coact x with
      | nil => rw [hc] at hg hh; rw [CoList.out_nil hg, CoList.out_nil hh]
      | cons e y =>
        rw [hc] at hg hh
        have tg := congrArg (fun s => s.entry n) (CoList.out_cons hg).2
        have th := congrArg (fun s => s.entry n) (CoList.out_cons hh).2
        exact tg.trans ((ih y).trans th.symm)

-- #region colist-values
/-- Count down to 1 and stop. The seed 3 gives 3, 2, 1. -/
def countdown : Nat → ListF Nat Nat
  | 0     => .nil
  | n + 1 => .cons (n + 1) n

/-- Always go on with the same seed. -/
def forever : Nat → ListF Nat Nat := fun n => .cons n n

example : (List.range 5).map (anaList countdown 3).entry = [some 3, some 2, some 1, none, none] := by decide
example : (anaList forever 7).entry 1000 = some 7 := by
  suffices h : ∀ n, (anaList forever 7).entry n = some 7 from h 1000
  intro n; induction n with
  | zero => rfl
  | succ n ih => exact ih
-- #endregion

-- #region embed
/-- Every finite list is a list that may be endless. -/
def embed {E : Type} (es : List E) : CoList E :=
  ⟨fun n => es[n]?, fun n h => by simp only [List.getElem?_eq_none_iff] at *; omega⟩

/-- But the endless ones are missed. -/
theorem ones_not_finite (es : List Nat) : embed es ≠ anaList forever 1 := by
  intro h
  have none_there : (embed es).entry es.length = none := by simp [embed]
  have some_there : ∀ n, (anaList forever 1).entry n = some 1 := by
    intro n; induction n with
    | zero => rfl
    | succ n ih => exact ih
  rw [h, some_there] at none_there
  cases none_there
-- #endregion

/-! ## Build, then consume -/

-- #region sort-tree
/-- One layer of the tree of calls: nothing to do, or a pivot between two smaller tasks. -/
inductive SortF (X : Type) where
  | done : SortF X
  | split (l : X) (pivot : Nat) (r : X) : SortF X

inductive SortTree where
  | done : SortTree
  | split (l : SortTree) (pivot : Nat) (r : SortTree) : SortTree
-- #endregion

-- #region sort-steps
def below (p : Nat) (xs : List Nat) : List Nat := xs.filter (· < p)
def above (p : Nat) (xs : List Nat) : List Nat := xs.filter (p ≤ ·)

/-- The coalgebra: turn a task into smaller tasks. -/
def divide : List Nat → SortF (List Nat)
  | []      => .done
  | p :: xs => .split (below p xs) p (above p xs)

/-- The algebra: put sorted parts together. -/
def join : SortF (List Nat) → List Nat
  | .done        => []
  | .split l p r => l ++ p :: r
-- #endregion

-- #region sort-shorter
/-- Each part is at most as long as `xs`, so it is shorter than `p :: xs`. -/
theorem below_shorter (p : Nat) (xs : List Nat) : (below p xs).length < (p :: xs).length :=
  Nat.lt_succ_of_le (List.length_filter_le _ _)
theorem above_shorter (p : Nat) (xs : List Nat) : (above p xs).length < (p :: xs).length :=
  Nat.lt_succ_of_le (List.length_filter_le _ _)
-- #endregion

-- #region sort-two
/-- First build the whole tree. This needs a reason to end: the tasks get shorter. -/
def growTree : List Nat → SortTree
  | []      => .done
  | p :: xs => .split (growTree (below p xs)) p (growTree (above p xs))
termination_by xs => xs.length
decreasing_by
  · exact below_shorter p xs
  · exact above_shorter p xs

/-- Then consume it. This is a catamorphism, and Lean needs no further reason. -/
def flatten : SortTree → List Nat
  | .done        => join .done
  | .split l p r => join (.split (flatten l) p (flatten r))
-- #endregion

-- #region sort-one
/-- Both at once: the tree is only the pattern of the calls. -/
def quicksort : List Nat → List Nat
  | []      => []
  | p :: xs => quicksort (below p xs) ++ p :: quicksort (above p xs)
termination_by xs => xs.length
decreasing_by
  · exact below_shorter p xs
  · exact above_shorter p xs

theorem quicksort_eq (xs : List Nat) : quicksort xs = flatten (growTree xs) := by
  induction xs using quicksort.induct with
  | case1 => rw [quicksort, growTree]; rfl
  | case2 p xs left right => rw [quicksort, growTree, left, right]; rfl
-- #endregion

-- #region hylo
/-- Build with `c` and consume with `alg` in one go. Allowed if every step makes the seed smaller. -/
def hylo {S : Type} {P : S → Type} {X A : Type} (c : X → (shape S P).obj X)
    (alg : (shape S P).obj A → A) (size : X → Nat)
    (smaller : ∀ x (p : P (c x).1), size ((c x).2 p) < size x) (x : X) : A :=
  alg ⟨(c x).1, fun p => hylo c alg size smaller ((c x).2 p)⟩
termination_by size x
decreasing_by exact smaller x p

/-- It satisfies the equation, and it is the only function that does. -/
theorem hylo_unique {S : Type} {P : S → Type} {X A : Type} (c : X → (shape S P).obj X)
    (alg : (shape S P).obj A → A) (size : X → Nat)
    (smaller : ∀ x (p : P (c x).1), size ((c x).2 p) < size x)
    (h : X → A) (eq : ∀ x, h x = alg ((shape S P).map h (c x))) (x : X) :
    h x = hylo c alg size smaller x := by
  rw [eq, hylo]
  have kids : (fun p => h ((c x).2 p)) = fun p => hylo c alg size smaller ((c x).2 p) :=
    funext fun p => hylo_unique c alg size smaller h eq ((c x).2 p)
  exact congrArg (fun k => alg ⟨(c x).1, k⟩) kids
termination_by size x
decreasing_by exact smaller x p
-- #endregion

end Cats.II.L8_2
