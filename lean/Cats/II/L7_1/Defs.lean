/-
Lecture II 7.1: Comonads. Definitions used by the exercises.
-/
import Cats.Functor
namespace Cats.II.L7_1
open Cats

/-! ## Three presentations of a comonad on types -/

-- #region cofish-comonad
/-- Presentation 1: `extract` and the co-fish. The laws are those of a category, plus `cofish_post`. -/
structure CofishComonad (W : Type → Type) where
  extract : {A : Type} → W A → A
  cofish  : {A B C : Type} → (W A → B) → (W B → C) → (W A → C)
  extract_cofish : ∀ {A B : Type} (f : W A → B), cofish extract f = f
  cofish_extract : ∀ {A B : Type} (f : W A → B), cofish f extract = f
  cofish_assoc : ∀ {A B C D : Type} (f : W A → B) (g : W B → C) (h : W C → D),
    cofish (cofish f g) h = cofish f (cofish g h)
  /-- running a plain function `k` last makes no difference to the co-fish -/
  cofish_post : ∀ {A B C X : Type} (f : W A → B) (g : W B → C) (k : C → X),
    cofish f (fun w => k (g w)) = fun w => k (cofish f g w)
-- #endregion

-- #region extend-comonad
/-- Presentation 2: `extract` and `extend`. -/
structure ExtendComonad (W : Type → Type) where
  extract : {A : Type} → W A → A
  extend  : {A B : Type} → (W A → B) → W A → W B
  extend_extract : ∀ {A : Type} (w : W A), extend extract w = w
  extract_extend : ∀ {A B : Type} (f : W A → B) (w : W A), extract (extend f w) = f w
  extend_extend  : ∀ {A B C : Type} (f : W A → B) (g : W B → C) (w : W A),
    extend g (extend f w) = extend (fun v => g (extend f v)) w
-- #endregion

-- #region dup-comonad
/-- Presentation 3: a functor with `extract` and `duplicate`. -/
structure DupComonad (W : Type → Type) where
  -- W is a functor
  map : {A B : Type} → (A → B) → (W A → W B)
  map_id   : ∀ {A : Type} (w : W A), map (fun a => a) w = w
  map_comp : ∀ {A B C : Type} (g : B → C) (f : A → B) (w : W A),
    map (fun a => g (f a)) w = map g (map f w)
  -- two polymorphic functions, both natural
  extract   : {A : Type} → W A → A
  duplicate : {A : Type} → W A → W (W A)
  extract_map   : ∀ {A B : Type} (f : A → B) (w : W A), extract (map f w) = f (extract w)
  duplicate_map : ∀ {A B : Type} (f : A → B) (w : W A),
    duplicate (map f w) = map (map f) (duplicate w)
  -- three laws
  extract_duplicate     : ∀ {A : Type} (w : W A), extract (duplicate w) = w
  map_extract_duplicate : ∀ {A : Type} (w : W A), map extract (duplicate w) = w
  duplicate_duplicate   : ∀ {A : Type} (w : W A),
    duplicate (duplicate w) = map duplicate (duplicate w)
-- #endregion

/-! ## Each from the others -/

-- #region extend-to-cofish
/-- The co-fish from extend: let `f` work at every place, then apply `g`. -/
def ExtendComonad.toCofish {W : Type → Type} (E : ExtendComonad W) : CofishComonad W where
  extract := E.extract
  cofish f g := fun w => g (E.extend f w)
  extract_cofish f := by funext w; exact congrArg f (E.extend_extract w)
  cofish_extract f := by funext w; exact E.extract_extend f w
  cofish_assoc f g h := by funext w; exact congrArg h (E.extend_extend f g w).symm
  cofish_post _ _ _ := rfl
-- #endregion

-- #region dup-to-extend
/-- Extend from duplicate: put the view from every place into that place, then map `f`. -/
def DupComonad.toExtend {W : Type → Type} (D : DupComonad W) : ExtendComonad W where
  extract := D.extract
  extend f w := D.map f (D.duplicate w)
  extend_extract w := D.map_extract_duplicate w
  extract_extend f w := by rw [D.extract_map, D.extract_duplicate]
  extend_extend f g w := by
    calc D.map g (D.duplicate (D.map f (D.duplicate w)))
      _ = D.map g (D.map (D.map f) (D.duplicate (D.duplicate w)))       := by rw [D.duplicate_map]
      _ = D.map g (D.map (D.map f) (D.map D.duplicate (D.duplicate w))) := by rw [D.duplicate_duplicate]
      _ = D.map (fun v => g (D.map f (D.duplicate v))) (D.duplicate w)  := by rw [← D.map_comp, ← D.map_comp]
-- #endregion

-- #region extend-to-dup
/-- Map and duplicate from extend. That `W` is a functor is now a consequence. -/
def ExtendComonad.toDup {W : Type → Type} (E : ExtendComonad W) : DupComonad W where
  map f w := E.extend (fun v => f (E.extract v)) w
  map_id w := E.extend_extract w
  map_comp g f w := by simp only [E.extend_extend, E.extract_extend]
  extract := E.extract
  duplicate w := E.extend (fun v => v) w
  extract_map f w := by rw [E.extract_extend]
  duplicate_map f w := by simp only [E.extend_extend, E.extract_extend]
  extract_duplicate w := E.extract_extend _ w
  map_extract_duplicate w := by simp only [E.extend_extend, E.extract_extend, E.extend_extract]
  duplicate_duplicate w := by simp only [E.extend_extend, E.extract_extend]
-- #endregion

-- #region round-trip
/-- From extend to duplicate and back: the same extend. -/
theorem extend_round_trip {W : Type → Type} (E : ExtendComonad W) {A B : Type}
    (f : W A → B) (w : W A) : E.toDup.toExtend.extend f w = E.extend f w := by
  show E.extend (fun v => f (E.extract v)) (E.extend (fun v => v) w) = E.extend f w
  simp only [E.extend_extend, E.extract_extend]

/-- From duplicate to extend and back: the same duplicate, and the same map. -/
theorem duplicate_round_trip {W : Type → Type} (D : DupComonad W) {A : Type} (w : W A) :
    D.toExtend.toDup.duplicate w = D.duplicate w := by
  show D.map (fun v => v) (D.duplicate w) = D.duplicate w
  rw [D.map_id]

theorem map_round_trip {W : Type → Type} (D : DupComonad W) {A B : Type} (f : A → B) (w : W A) :
    D.toExtend.toDup.map f w = D.map f w := by
  show D.map (fun v => f (D.extract v)) (D.duplicate w) = D.map f w
  rw [D.map_comp f D.extract, D.map_extract_duplicate]
-- #endregion

/-! ## Out and in -/

-- #region no-way-out
/-- There is no way to get an `A` out of an `Option A` that works for every type `A`. -/
theorem no_way_out (out : (A : Type) → Option A → A) : False :=
  (out Empty none).elim

/-- There is no way to put an `A` into an `A × E` that works for every `A` and every `E`. -/
theorem no_way_in (into : (A E : Type) → A → A × E) : False :=
  (into Unit Empty ()).2.elim
-- #endregion

/-! ## The environment comonad -/

-- #region env
/-- A value together with an environment. -/
abbrev Env (E A : Type) : Type := A × E

def Env.extract {E A : Type} (w : Env E A) : A := w.1

/-- `f` runs in the environment, and so does `g`. -/
def Env.cofish {E A B C : Type} (f : Env E A → B) (g : Env E B → C) : Env E A → C :=
  fun w =>
    let b := f w
    g (b, w.2)
-- #endregion

-- #region shop
/-- What the price of an order depends on, apart from the order. All amounts in euros. -/
structure Shop where
  vat      : Nat   -- in per cent
  freeFrom : Nat   -- orders of at least this price are sent for free

def gross : Env Shop Nat → Nat
  | (net, s) => net + net * s.vat / 100

def withPostage : Env Shop Nat → Nat
  | (price, s) => if price < s.freeFrom then price + 5 else price

def here : Shop := { vat := 20, freeFrom := 50 }

#guard gross (40, here) == 48
#guard withPostage (48, here) == 53
#guard Env.cofish gross withPostage (40, here) == 53
#guard Env.cofish gross withPostage (50, here) == 60   -- 50 becomes 60, and that is sent for free
-- #endregion

-- #region env-comonad
def envComonad (E : Type) : DupComonad (Env E) where
  map f w := (f w.1, w.2)
  map_id _ := rfl
  map_comp _ _ _ := rfl
  extract := Env.extract
  duplicate w := (w, w.2)        -- from (a, e) to ((a, e), e)
  extract_map _ _ := rfl
  duplicate_map _ _ := rfl
  extract_duplicate _ := rfl
  map_extract_duplicate _ := rfl
  duplicate_duplicate _ := rfl

/-- The co-fish that comes out of `duplicate` is the one we started with. -/
example {E A B C : Type} (f : Env E A → B) (g : Env E B → C) :
    (envComonad E).toExtend.toCofish.cofish f g = Env.cofish f g := rfl
-- #endregion

-- #region reader
/-- The Reader monad of Lecture I 10.1. -/
def Reader (E A : Type) : Type := E → A

def Reader.ret {E A : Type} (a : A) : Reader E A := fun _ => a

def Reader.fish {E A B C : Type} (f : A → Reader E B) (g : B → Reader E C) : A → Reader E C :=
  fun a => fun e => g (f a e) e
-- #endregion

-- #region curry
/-- From a function out of a pair to a function that waits for the environment. -/
def curry {E A B : Type} (f : Env E A → B) : A → Reader E B := fun a e => f (a, e)
def uncurry {E A B : Type} (f : A → Reader E B) : Env E A → B := fun w => f w.1 w.2

example {E A B : Type} (f : Env E A → B) : uncurry (curry f) = f := rfl
example {E A B : Type} (f : A → Reader E B) : curry (uncurry f) = f := rfl

/-- Currying turns the co-fish into the fish, and `extract` into `ret`. -/
theorem curry_cofish {E A B C : Type} (f : Env E A → B) (g : Env E B → C) :
    curry (Env.cofish f g) = Reader.fish (curry f) (curry g) := rfl
theorem curry_extract {E A : Type} : curry (Env.extract (E := E) (A := A)) = Reader.ret := rfl
-- #endregion

/-! ## Streams -/

-- #region stream
/-- As in Lecture II 4.1: an endless sequence, given by the rule for its entries. -/
def Stream (A : Type) : Type := Nat → A

namespace Stream
variable {A B : Type}

def head (s : Stream A) : A := s 0
def tail (s : Stream A) : Stream A := fun n => s (n + 1)
def cons (a : A) (s : Stream A) : Stream A
  | 0     => a
  | n + 1 => s n
def map (f : A → B) (s : Stream A) : Stream B := fun n => f (s n)

/-- The first `n` entries, to look at. -/
def take (n : Nat) (s : Stream A) : List A := (List.range n).map s
-- #endregion

-- #region stream-dup
/-- Row `n` is the stream as it looks from place `n`. Its entry `k` is `k` steps further on. -/
def duplicate (s : Stream A) : Stream (Stream A) := fun n => fun k => s (n + k)

/-- The same by head and tail: first the whole stream, then the views from the tail. -/
theorem duplicate_eq (s : Stream A) : duplicate s = cons s (duplicate s.tail) := by
  funext n k
  cases n with
  | zero   => exact congrArg s (Nat.zero_add k)
  | succ n => exact congrArg s (Nat.add_right_comm n 1 k)
-- #endregion
end Stream

-- #region stream-comonad
def streamComonad : DupComonad Stream where
  map := Stream.map
  map_id _ := rfl
  map_comp _ _ _ := rfl
  extract := Stream.head
  duplicate := Stream.duplicate
  extract_map _ _ := rfl
  duplicate_map _ _ := rfl
  extract_duplicate s := by funext k; exact congrArg s (Nat.zero_add k)
  map_extract_duplicate _ := rfl
  duplicate_duplicate s := by funext i j k; exact congrArg s (Nat.add_assoc i j k)
-- #endregion

-- #region average
def Stream.extend {A B : Type} (f : Stream A → B) (s : Stream A) : Stream B :=
  Stream.map f (Stream.duplicate s)

/-- The sum of the first `n` entries: the head, and `n - 1` more from the tail. -/
def sumFirst : Nat → Stream Nat → Nat
  | 0,     _ => 0
  | n + 1, s => s.head + sumFirst n s.tail

def average (n : Nat) (s : Stream Nat) : Nat := sumFirst n s / n

def movingAverage (n : Nat) : Stream Nat → Stream Nat := Stream.extend (average n)

/-- Seven measurements. After that the instrument is off and reports 0. -/
def measured : Stream Nat := fun n => [3, 5, 10, 6, 2, 4, 9].getD n 0

#guard (movingAverage 3 measured).take 5 == [6, 7, 6, 4, 5]
-- #endregion

-- #region rising
/-- Is the next entry larger than this one? -/
def rising (s : Stream Nat) : Bool := s 0 < s 1

#guard (Stream.extend rising (movingAverage 3 measured)).take 4 == [true, false, false, true]

/-- One step that smooths and compares, in place of two passes. -/
def smoothRising : Stream Nat → Bool := fun s => rising (Stream.extend (average 3) s)

#guard (Stream.extend smoothRising measured).take 4 == [true, false, false, true]
-- #endregion

/-! ## Moving about -/

-- #region moves
/-- A monoid of moves on a type `E` of places: staying, and one move after another. -/
structure Moves (E : Type) where
  stay : E
  and  : E → E → E
  stay_and : ∀ x, and stay x = x
  and_stay : ∀ x, and x stay = x
  assoc : ∀ x y z, and (and x y) z = and x (and y z)

/-- `w x` is what you see after the move `x`. Every monoid of moves gives a comonad. -/
def movesComonad {E : Type} (M : Moves E) : DupComonad (fun A => E → A) where
  map f w := fun x => f (w x)
  map_id _ := rfl
  map_comp _ _ _ := rfl
  extract w := w M.stay
  duplicate w := fun x => fun y => w (M.and x y)   -- go to x, and look from there
  extract_map _ _ := rfl
  duplicate_map _ _ := rfl
  extract_duplicate w := by funext y; exact congrArg w (M.stay_and y)
  map_extract_duplicate w := by funext x; exact congrArg w (M.and_stay x)
  duplicate_duplicate w := by funext x y z; exact congrArg w (M.assoc x y z)
-- #endregion

-- #region four-moves
/-- Forwards only: this is the stream comonad again. -/
def steps : Moves Nat := ⟨0, (· + ·), Nat.zero_add, Nat.add_zero, Nat.add_assoc⟩
example (s : Stream Nat) : (movesComonad steps).duplicate s = streamComonad.duplicate s := rfl

/-- Both directions: a tape without ends. -/
def bothWays : Moves Int := ⟨0, (· + ·), Int.zero_add, Int.add_zero, Int.add_assoc⟩

/-- A ring of eight cells. Adding is done modulo 8, so after cell 7 comes cell 0. -/
def ring8 : Moves (Fin 8) := ⟨0, (· + ·), by decide, by decide, by decide⟩

/-- A plane, with moves (right, down). -/
def plane : Moves (Int × Int) where
  stay := (0, 0)
  and p q := (p.1 + q.1, p.2 + q.2)
  stay_and _ := Prod.ext (Int.zero_add _) (Int.zero_add _)
  and_stay _ := Prod.ext (Int.add_zero _) (Int.add_zero _)
  assoc _ _ _ := Prod.ext (Int.add_assoc _ _ _) (Int.add_assoc _ _ _)
-- #endregion

-- #region automaton
/-- A row of eight cells, on or off, seen from one of them. -/
abbrev Ring : Type := Fin 8 → Bool

/-- "Exactly one of my two neighbours is on." (To the left is one step back, or seven forward.) -/
def oneNeighbour (w : Ring) : Bool := w 7 != w 1

/-- One generation: every cell asks the same question from its own place. -/
def step (rule : Ring → Bool) : Ring → Ring := (movesComonad ring8).toExtend.extend rule

def start : Ring := fun x => x == 3

def draw (w : Ring) : String :=
  String.join ((List.finRange 8).map fun x => if w x then "#" else ".")

#guard draw start == "...#...."
#guard draw (step oneNeighbour start) == "..#.#..."
#guard draw (step oneNeighbour (step oneNeighbour start)) == ".#...#.."
#guard draw (step oneNeighbour (step oneNeighbour (step oneNeighbour start))) == "#.#.#.#."
-- #endregion

/-! ## Wrong duplicates -/

-- #region wrong-duplicates
/-- Three places, as a list. The first one is the focus. -/
abbrev Three (A : Type) : Type := Fin 3 → A
def Three.list {A : Type} (w : Three A) : List A := [w 0, w 1, w 2]
def abc : Three Char | 0 => 'a' | 1 => 'b' | 2 => 'c'

def dupTurn  {A : Type} (w : Three A) : Three (Three A) := fun x y => w (x + y)
def dupCopy  {A : Type} (w : Three A) : Three (Three A) := fun _ y => w y
def dupStuck {A : Type} (w : Three A) : Three (Three A) := fun x _ => w x
def dupNosy  {A : Type} (w : Three A) : Three (Three A) := fun x y =>
  if x = 0 then w y else if y = 0 then w x else w 0

-- extract after duplicate should give abc back
#guard (dupTurn abc 0).list  == ['a', 'b', 'c']
#guard (dupCopy abc 0).list  == ['a', 'b', 'c']
#guard (dupStuck abc 0).list == ['a', 'a', 'a']            -- broken
#guard (dupNosy abc 0).list  == ['a', 'b', 'c']
-- so should the focus of every view
#guard Three.list (fun x => dupTurn abc x 0)  == ['a', 'b', 'c']
#guard Three.list (fun x => dupCopy abc x 0)  == ['a', 'a', 'a']   -- broken
#guard Three.list (fun x => dupStuck abc x 0) == ['a', 'b', 'c']
#guard Three.list (fun x => dupNosy abc x 0)  == ['a', 'b', 'c']
-- `dupNosy` passes both, and breaks the third law: two ways to three layers, compared at (1, 1, 2)
#guard dupNosy (dupNosy abc) 1 1 2 == 'c'
#guard dupNosy (dupNosy abc 1) 1 2 == 'b'
-- #endregion

/-! ## Functors that are not comonads -/

-- #region empty-test
/-- If there is an `F Empty`, nothing can be extracted from it. -/
theorem no_extract {F : Type → Type} (w : F Empty) (D : DupComonad F) : False :=
  (D.extract w).elim

example (D : DupComonad Option) : False := no_extract none D
example (D : DupComonad List) : False := no_extract [] D
example (D : DupComonad (Except String)) : False := no_extract (.error "no value") D
-- #endregion

-- #region unordered
/-- Pairs in which nobody can tell which part is the first: (x, y) and (y, x) are made equal. -/
def Unordered (A : Type) : Type := Quot fun p q : A × A => q = (p.2, p.1)

def Unordered.mk {A : Type} (x y : A) : Unordered A := Quot.mk _ (x, y)
theorem Unordered.swap {A : Type} (x y : A) : mk x y = mk y x := Quot.sound rfl

def Unordered.map {A B : Type} (f : A → B) : Unordered A → Unordered B :=
  Quot.lift (fun p => mk (f p.1) (f p.2)) (by intro p q h; subst h; exact swap _ _)

/-- No comonad has this functor. The laws are not even needed: a natural `extract` is too much. -/
theorem unordered_no_extract (D : DupComonad Unordered)
    (same : ∀ {A B : Type} (f : A → B) (w : Unordered A), D.map f w = Unordered.map f w) : False := by
  let w := Unordered.mk true false
  have still : Unordered.map (!·) w = w := Unordered.swap false true
  have h : D.extract (D.map (!·) w) = !D.extract w := D.extract_map (!·) w
  rw [same, still] at h
  cases hx : D.extract w <;> rw [hx] at h <;> contradiction
-- #endregion

/-! ## For the exercises -/

-- #region tails
/-- A list with at least one element. The first one is the focus. -/
inductive NonEmpty (A : Type) where
  | last : A → NonEmpty A
  | more : A → NonEmpty A → NonEmpty A
deriving BEq, Repr, DecidableEq

def NonEmpty.map {A B : Type} (f : A → B) : NonEmpty A → NonEmpty B
  | .last a   => .last (f a)
  | .more a w => .more (f a) (w.map f)

def NonEmpty.head {A : Type} : NonEmpty A → A
  | .last a   => a
  | .more a _ => a
-- #endregion

-- #region window
/-- The cells around the centre that a rule for the Game of Life may look at. -/
def around : List (Int × Int) :=
  [(-1, -1), (0, -1), (1, -1), (-1, 0), (1, 0), (-1, 1), (0, 1), (1, 1)]

/-- Three cells in a row, seen from the middle one. -/
def blinker : Int × Int → Bool := fun p => p.2 == 0 && (p.1 == -1 || p.1 == 0 || p.1 == 1)
-- #endregion

end Cats.II.L7_1
