/-
Lecture 10.1: Monads. Definitions used by the exercises.
-/
import Cats.Category
import Cats.Constructions
import Cats.NatTrans
namespace Cats.I.L10_1
open Cats

universe u v

/-! ## Three presentations of a monad on types -/

-- #region fish-monad
/-- Presentation 1: `ret` and the fish. The laws are those of a category, plus `fish_pre`. -/
structure FishMonad (M : Type → Type) where
  ret  : {A : Type} → A → M A
  fish : {A B C : Type} → (A → M B) → (B → M C) → (A → M C)
  ret_fish : ∀ {A B : Type} (f : A → M B), fish ret f = f
  fish_ret : ∀ {A B : Type} (f : A → M B), fish f ret = f
  fish_assoc : ∀ {A B C D : Type} (f : A → M B) (g : B → M C) (h : C → M D),
    fish (fish f g) h = fish f (fish g h)
  /-- running a plain function `k` first makes no difference to the fish -/
  fish_pre : ∀ {X A B C : Type} (k : X → A) (f : A → M B) (g : B → M C),
    fish (fun x => f (k x)) g = fun x => fish f g (k x)
-- #endregion

-- #region bind-monad
/-- Presentation 2: `ret` and `bind`. This is the one programming languages use. -/
structure BindMonad (M : Type → Type) where
  ret  : {A : Type} → A → M A
  bind : {A B : Type} → M A → (A → M B) → M B
  ret_bind : ∀ {A B : Type} (a : A) (f : A → M B), bind (ret a) f = f a
  bind_ret : ∀ {A : Type} (m : M A), bind m ret = m
  bind_assoc : ∀ {A B C : Type} (m : M A) (f : A → M B) (g : B → M C),
    bind (bind m f) g = bind m (fun a => bind (f a) g)
-- #endregion

-- #region join-monad
/-- Presentation 3: a functor with `ret` and `join`. This is the one mathematicians use. -/
structure JoinMonad (M : Type → Type) where
  -- M is a functor
  map : {A B : Type} → (A → B) → (M A → M B)
  map_id   : ∀ {A : Type} (m : M A), map (fun a => a) m = m
  map_comp : ∀ {A B C : Type} (g : B → C) (f : A → B) (m : M A),
    map (fun a => g (f a)) m = map g (map f m)
  -- two polymorphic functions, both natural
  ret  : {A : Type} → A → M A
  join : {A : Type} → M (M A) → M A
  map_ret  : ∀ {A B : Type} (f : A → B) (a : A), map f (ret a) = ret (f a)
  map_join : ∀ {A B : Type} (f : A → B) (mm : M (M A)), map f (join mm) = join (map (map f) mm)
  -- three laws
  join_ret     : ∀ {A : Type} (m : M A), join (ret m) = m
  join_map_ret : ∀ {A : Type} (m : M A), join (map ret m) = m
  join_join    : ∀ {A : Type} (mmm : M (M (M A))), join (join mmm) = join (map join mmm)
-- #endregion

/-! ## Each from the others -/

-- #region bind-to-fish
/-- The fish from bind: run `f`, and bind the result to `g`. -/
def BindMonad.toFish {M : Type → Type} (B : BindMonad M) : FishMonad M where
  ret := B.ret
  fish f g := fun a => B.bind (f a) g
  ret_fish f := by funext a; exact B.ret_bind a f
  fish_ret f := by funext a; exact B.bind_ret (f a)
  fish_assoc f g h := by funext a; exact B.bind_assoc (f a) g h
  fish_pre _ _ _ := rfl
-- #endregion

-- #region join-to-bind
/-- Bind from join: map the function over the value, then flatten. -/
def JoinMonad.toBind {M : Type → Type} (J : JoinMonad M) : BindMonad M where
  ret := J.ret
  bind m f := J.join (J.map f m)
  ret_bind a f := by rw [J.map_ret, J.join_ret]
  bind_ret m := J.join_map_ret m
  bind_assoc m f g := by
    calc J.join (J.map g (J.join (J.map f m)))
      _ = J.join (J.join (J.map (J.map g) (J.map f m)))     := by rw [J.map_join]
      _ = J.join (J.map J.join (J.map (J.map g) (J.map f m))) := by rw [J.join_join]
      _ = J.join (J.map (fun a => J.join (J.map g (f a))) m) := by rw [← J.map_comp, ← J.map_comp]
-- #endregion

-- #region bind-to-join
/-- Map and join from bind. That `M` is a functor is now a consequence. -/
def BindMonad.toJoin {M : Type → Type} (B : BindMonad M) : JoinMonad M where
  map f m := B.bind m (fun a => B.ret (f a))
  map_id m := B.bind_ret m
  map_comp g f m := by simp only [B.bind_assoc, B.ret_bind]
  ret  := B.ret
  join mm := B.bind mm (fun m => m)
  map_ret f a := by rw [B.ret_bind]
  map_join f mm := by simp only [B.bind_assoc, B.ret_bind]
  join_ret m := B.ret_bind m _
  join_map_ret m := by simp only [B.bind_assoc, B.ret_bind, B.bind_ret]
  join_join mmm := by simp only [B.bind_assoc, B.ret_bind]
-- #endregion

-- #region round-trip
/-- From bind to join and back: the same bind. -/
theorem bind_round_trip {M : Type → Type} (B : BindMonad M) {A C : Type} (m : M A) (f : A → M C) :
    B.toJoin.toBind.bind m f = B.bind m f := by
  show B.bind (B.bind m (fun a => B.ret (f a))) (fun m => m) = B.bind m f
  simp only [B.bind_assoc, B.ret_bind]

/-- From join to bind and back: the same join, and the same map. -/
theorem join_round_trip {M : Type → Type} (J : JoinMonad M) {A : Type} (mm : M (M A)) :
    J.toBind.toJoin.join mm = J.join mm := by
  show J.join (J.map (fun m => m) mm) = J.join mm
  rw [J.map_id]

theorem map_round_trip {M : Type → Type} (J : JoinMonad M) {A B : Type} (f : A → B) (m : M A) :
    J.toBind.toJoin.map f m = J.map f m := by
  show J.join (J.map (fun a => J.ret (f a)) m) = J.map f m
  rw [J.map_comp J.ret f, J.join_map_ret]
-- #endregion

/-! ## Option: a computation that may have no result -/

-- #region option-ops
def optJoin {A : Type} : Option (Option A) → Option A
  | some (some a) => some a
  | _             => none

def optBind {A B : Type} : Option A → (A → Option B) → Option B
  | none,   _ => none      -- f is not called; there is nothing to call it with
  | some a, f => f a
-- #endregion

-- #region option-monad
def optionMonad : BindMonad Option where
  ret  := some
  bind := optBind
  ret_bind _ _ := rfl
  bind_ret m := by cases m <;> rfl
  bind_assoc m _ _ := by cases m <;> rfl
-- #endregion

-- #region boss
/-- A tiny staff list. Not everybody has a boss, and not everybody has a phone. -/
def bossOf : String → Option String
  | "Ann" => some "Cy"
  | "Bo"  => some "Dee"
  | "Cy"  => some "Eve"
  | _     => none

def phoneOf : String → Option Nat
  | "Cy"  => some 12
  | "Eve" => some 99
  | _     => none
-- #endregion

-- #region boss-plain
/-- The phone of the boss of the boss, without the monad: one `match` for each step. -/
def bigBossPhonePlain (name : String) : Option Nat :=
  match bossOf name with
  | none => none
  | some b =>
    match bossOf b with
    | none => none
    | some c =>
      match phoneOf c with
      | none => none
      | some p => some p
-- #endregion

-- #region boss-bind
/-- The same with bind. The three `none => none` lines have moved into `optBind`. -/
def bigBossPhone (name : String) : Option Nat :=
  optBind (bossOf name) fun b =>
  optBind (bossOf b) fun c =>
  phoneOf c

#guard bigBossPhone "Ann" == some 99   -- Ann, then Cy, then Eve, then 99
#guard bigBossPhone "Bo"  == none      -- Dee has no boss
#guard bigBossPhone "Eve" == none      -- Eve has no boss, so nothing else is asked
-- #endregion

theorem bigBoss_same (n : String) : bigBossPhonePlain n = bigBossPhone n := by
  unfold bigBossPhonePlain bigBossPhone
  cases bossOf n with
  | none => rfl
  | some b =>
    show (match bossOf b with
      | none => none
      | some c => match phoneOf c with
        | none => none
        | some p => some p) = optBind (bossOf b) fun c => phoneOf c
    cases bossOf b with
    | none => rfl
    | some c =>
      show (match phoneOf c with | none => none | some p => some p) = phoneOf c
      cases phoneOf c <;> rfl

/-! ## Except: a computation that may fail, and says why -/

-- #region except
/-- The square root, rounded down. -/
def floorRoot (n : Nat) : Nat := ((List.range (n + 2)).find? (fun r => r * r > n)).getD 1 - 1

def rootE (x : Int) : Except String Nat :=
  if x < 0 then .error s!"root of {x}" else .ok (floorRoot x.toNat)

def divE (a b : Nat) : Except String Nat :=
  if b = 0 then .error "division by zero" else .ok (a / b)

def excBind {E A B : Type} : Except E A → (A → Except E B) → Except E B
  | .error e, _ => .error e      -- skip f, and pass the message on
  | .ok a,    f => f a

/-- 100 divided by the root of `x - 5`. Two things can go wrong. -/
def calc100 (x : Int) : Except String Nat :=
  excBind (rootE (x - 5)) fun r =>
  divE 100 r
-- #endregion

-- #region except-tests
#guard calc100 30 matches .ok 20                       -- root of 25 is 5, and 100 / 5 = 20
#guard calc100 5  matches .error "division by zero"    -- the root was fine, the division was not
#guard calc100 1  matches .error "root of -4"          -- the division was never tried
-- #endregion

/-! ## Logging -/

-- #region logged
/-- Lecture 3.2's embellishment: a value with a message. -/
abbrev Logged (A : Type) : Type := A × String

def logRet {A : Type} (a : A) : Logged A := (a, "")

def logBind {A B : Type} (m : Logged A) (f : A → Logged B) : Logged B :=
  ((f m.1).1, m.2 ++ (f m.1).2)

/-- The outer message was written first, so it goes on the left. -/
def logJoin {A : Type} (mm : Logged (Logged A)) : Logged A :=
  (mm.1.1, mm.2 ++ mm.1.2)

#guard logJoin ((7, "g "), "f ") == ((7, "f g ") : Nat × String)
-- #endregion

/-! ## Lists: several results -/

-- #region list-ops
def listJoin {A : Type} : List (List A) → List A
  | []        => []
  | xs :: xss => xs ++ listJoin xss

def listBind {A B : Type} (xs : List A) (f : A → List B) : List B :=
  listJoin (xs.map f)

#guard listJoin [[1, 2], [], [3]] == [1, 2, 3]
#guard listBind [1, 2, 3] (fun n => [n, 10 * n]) == [1, 10, 2, 20, 3, 30]
-- #endregion

-- #region list-lemmas
theorem listJoin_append {A : Type} (xss yss : List (List A)) :
    listJoin (xss ++ yss) = listJoin xss ++ listJoin yss := by
  induction xss with
  | nil => rfl
  | cons xs xss ih =>
    show xs ++ listJoin (xss ++ yss) = (xs ++ listJoin xss) ++ listJoin yss
    rw [ih, List.append_assoc]
-- #endregion

-- #region list-monad
def listMonad : JoinMonad List where
  map := List.map
  map_id xs := by simp
  map_comp g f xs := by simp
  ret a := [a]
  join  := listJoin
  map_ret _ _ := rfl
  map_join f xss := by
    induction xss with
    | nil => rfl
    | cons xs xss ih =>
      show (xs ++ listJoin xss).map f = xs.map f ++ listJoin (xss.map (List.map f))
      rw [List.map_append, ih]
  join_ret xs := List.append_nil xs
  join_map_ret xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      show [x] ++ listJoin (xs.map fun a => [a]) = x :: xs
      rw [ih]; rfl
  join_join xsss := by
    induction xsss with
    | nil => rfl
    | cons xss xsss ih =>
      show listJoin (xss ++ listJoin xsss) = listJoin xss ++ listJoin (xsss.map listJoin)
      rw [listJoin_append, ih]
-- #endregion

-- #region triangles
/-- All right-angled triangles with whole sides up to `n`: three choices, then a test. -/
def triangles (n : Nat) : List (Nat × Nat × Nat) :=
  listBind (List.range (n + 1)) fun c =>
  listBind (List.range c) fun b =>
  listBind (List.range b) fun a =>
  if a ≠ 0 ∧ a * a + b * b = c * c then [(a, b, c)] else []

#guard triangles 13 == [(3, 4, 5), (6, 8, 10), (5, 12, 13)]
-- #endregion

/-! ## State -/

-- #region state
/-- A computation that may read and change a state of type `S`, and produces an `A`. -/
def State (S A : Type) : Type := S → A × S
-- #endregion

-- #region tickets-plain
/-- The ticket counter of Lecture 6.2, with the counter passed along. -/
def ticketPlain (counter : Nat) : Nat × Nat := (counter + 1, counter + 1)

/-- Three tickets, added up. Every line must hand its state to the next one. -/
def threePlain (s₀ : Nat) : Nat × Nat :=
  let (a, s₁) := ticketPlain s₀
  let (b, s₂) := ticketPlain s₁
  let (c, s₃) := ticketPlain s₂
  (a + b + c, s₃)

#guard threePlain 0 == (6, 3)     -- tickets 1, 2, 3
#guard threePlain 10 == (36, 13)  -- tickets 11, 12, 13
-- #endregion

-- #region state-ops
/-- Produce `a` and leave the state alone. -/
def State.ret {S A : Type} (a : A) : State S A :=
  fun s => (a, s)

/-- Run `m`, give its value to `f`, and run what `f` returns in the *new* state. -/
def State.bind {S A B : Type} (m : State S A) (f : A → State S B) : State S B :=
  fun s =>
    let (a, s') := m s
    f a s'

/-- Change the value, leave the state as `m` left it. -/
def State.map {S A B : Type} (f : A → B) (m : State S A) : State S B :=
  fun s =>
    let (a, s') := m s
    (f a, s')

/-- Run the outer computation. Its value is another computation: run that one next. -/
def State.join {S A : Type} (mm : State S (State S A)) : State S A :=
  fun s =>
    let (m, s') := mm s
    m s'
-- #endregion

-- #region state-prims
/-- Give me the current state as a value. -/
def State.get {S : Type} : State S S := fun s => (s, s)

/-- Replace the state. There is nothing interesting to return. -/
def State.set {S : Type} (new : S) : State S Unit := fun _ => ((), new)
-- #endregion

-- #region tickets-bind
def ticket : State Nat Nat := fun n => (n + 1, n + 1)

def threeTickets : State Nat Nat :=
  State.bind ticket fun a =>
  State.bind ticket fun b =>
  State.bind ticket fun c =>
  State.ret (a + b + c)

/-- The two programs are the same function. -/
theorem three_same : threeTickets = threePlain := rfl
-- #endregion

-- #region state-monad
def stateMonad (S : Type) : BindMonad (State S) where
  ret  := State.ret
  bind := State.bind
  ret_bind _ _ := rfl
  bind_ret _ := rfl
  bind_assoc _ _ _ := rfl
-- #endregion

-- #region input
/-- `getChar` from Lecture 2.1: the state is the input that is still waiting. -/
def getChar : State (List Char) (Option Char)
  | []      => (none, [])
  | c :: cs => (some c, cs)

def twoChars : State (List Char) (Option Char × Option Char) :=
  State.bind getChar fun x =>
  State.bind getChar fun y =>
  State.ret (x, y)

#guard twoChars ['h', 'i', '!'] == ((some 'h', some 'i'), ['!'])
-- #endregion

/-! ## do-notation -/

-- #region instances
/-- Tell Lean's own class `Monad` about State and List. Then `do` works for them. -/
instance (S : Type) : Monad (State S) where
  pure := State.ret
  bind := State.bind

instance : Monad List where
  pure a := [a]
  bind   := listBind
-- #endregion

-- #region do-tickets
def threeDo : State Nat Nat := do
  let a ← ticket
  let b ← ticket
  let c ← ticket
  return a + b + c

/-- It unfolds to the chain of binds. -/
example : threeDo = threeTickets := rfl
-- #endregion

-- #region do-steps
/-- One line at a time. All four are the same function. -/
def double₀ : State Nat Nat := do
  let a ← ticket
  State.set (10 * a)
  let b ← ticket
  return a + b

def double₁ : State Nat Nat :=
  ticket >>= fun a => do          -- `let a ← ticket` became bind and `fun a =>`
    State.set (10 * a)
    let b ← ticket
    return a + b

def double₂ : State Nat Nat :=
  ticket >>= fun a =>
  State.set (10 * a) >>= fun _ => do   -- no name was given, so the value is ignored
    let b ← ticket
    return a + b

def double₃ : State Nat Nat :=
  ticket >>= fun a =>
  State.set (10 * a) >>= fun _ =>
  ticket >>= fun b =>
  pure (a + b)

example : double₀ = double₁ := rfl
example : double₁ = double₂ := rfl
example : double₂ = double₃ := rfl
#guard double₀ 0 == (12, 11)     -- a = 1, state becomes 10, b = 11
-- #endregion

-- #region do-everywhere
/-- The same notation for three other monads. -/
def bigBossDo (name : String) : Option Nat := do
  let b ← bossOf name
  let c ← bossOf b
  phoneOf c

def calcDo (x : Int) : Except String Nat := do
  let r ← rootE (x - 5)
  divE 100 r

def trianglesDo (n : Nat) : List (Nat × Nat × Nat) := do
  let c ← List.range (n + 1)
  let b ← List.range c
  let a ← List.range b
  if a ≠ 0 ∧ a * a + b * b = c * c then [(a, b, c)] else []

#guard bigBossDo "Ann" == some 99
#guard calcDo 5 matches .error "division by zero"
example : trianglesDo = triangles := rfl
-- #endregion

-- #region early-return
/-- `pure` in the middle of a block does not leave the block. `return` does, in Lean. -/
def pureInTheMiddle : State Nat Nat := do
  let _ ← (pure 7 : State Nat Nat)
  ticket

def returnInTheMiddle (stop : Bool) : State Nat Nat := do
  if stop then return 7
  ticket

#guard pureInTheMiddle 0 == (1, 1)
#guard returnInTheMiddle true 0 == (7, 0)
#guard returnInTheMiddle false 0 == (1, 1)
-- #endregion

/-! ## The definition in category theory -/

-- #region monad-on
/-- A monad whose functor is `T`: a unit `η`, a multiplication `μ`, and three laws. -/
structure MonadOn {C : Type u} [Category.{u, v} C] (T : Functor C C) where
  η : NatTrans (Functor.id C) T
  μ : NatTrans (T.comp T) T
  left_unit  : ∀ A, μ.app A ⊚ η.app (T.obj A) = 𝟙 (T.obj A)
  right_unit : ∀ A, μ.app A ⊚ T.map (η.app A) = 𝟙 (T.obj A)
  assoc : ∀ A, μ.app A ⊚ μ.app (T.obj A) = μ.app A ⊚ T.map (μ.app A)
-- #endregion

-- #region whisker
/-- `T α`: apply `T` to every component. In components, `α` happens *inside* a `T`. -/
def inside {C : Type u} [Category.{u, v} C] {F G : Functor C C} (T : Functor C C)
    (α : NatTrans F G) : NatTrans (T.comp F) (T.comp G) where
  app A := T.map (α.app A)
  naturality f := by
    show T.map (G.map f) ⊚ T.map (α.app _) = T.map (α.app _) ⊚ T.map (F.map f)
    rw [← T.map_comp, ← T.map_comp, α.naturality]

/-- `α T`: take the components of `α` at objects of the form `T A`. Here `T` is *inside*. -/
def outside {C : Type u} [Category.{u, v} C] {F G : Functor C C}
    (α : NatTrans F G) (T : Functor C C) : NatTrans (F.comp T) (G.comp T) where
  app A := α.app (T.obj A)
  naturality f := α.naturality (T.map f)
-- #endregion

-- #region monad-diagrams
/-- The laws once more, now as equations between natural transformations. No object is mentioned. -/
theorem MonadOn.square {C : Type u} [Category.{u, v} C] {T : Functor C C} (M : MonadOn T) :
    M.μ.vcomp (outside M.μ T) = M.μ.vcomp (inside T M.μ) :=
  NatTrans.ext M.assoc

theorem MonadOn.left_triangle {C : Type u} [Category.{u, v} C] {T : Functor C C} (M : MonadOn T) :
    M.μ.vcomp (outside M.η T) = NatTrans.id T :=
  NatTrans.ext M.left_unit

theorem MonadOn.right_triangle {C : Type u} [Category.{u, v} C] {T : Functor C C} (M : MonadOn T) :
    M.μ.vcomp (inside T M.η) = NatTrans.id T :=
  NatTrans.ext M.right_unit
-- #endregion

-- #region to-monad-on
/-- `M` and `map` form a functor from types to types … -/
def JoinMonad.functor {M : Type → Type} (J : JoinMonad M) : Functor Type Type where
  obj := M
  map f := J.map f
  map_id _ := funext J.map_id
  map_comp g f := funext (J.map_comp g f)

/-- … and `ret` and `join` make it a monad. -/
def JoinMonad.toMonadOn {M : Type → Type} (J : JoinMonad M) : MonadOn J.functor where
  η := { app := fun _ => J.ret, naturality := fun f => funext (J.map_ret f) }
  μ := { app := fun _ => J.join, naturality := fun f => funext (J.map_join f) }
  left_unit  _ := funext J.join_ret
  right_unit _ := funext J.join_map_ret
  assoc _ := funext J.join_join
-- #endregion

/-! ## Functors without a monad structure, and with several -/

-- #region const
/-- The constant functor on types: every type goes to `R`, every function to the identity. -/
def constF (R : Type) : Functor Type Type where
  obj _ := R
  map _ := fun r => r
  map_id _ := rfl
  map_comp _ _ := rfl

/-- No monad has the constant functor at the empty type as its functor: there is no `η`. -/
theorem no_unit (M : MonadOn (constF Empty)) : False :=
  (M.η.app Unit ()).elim
-- #endregion

-- #region two-monads
/-- One functor, `A ↦ A × Nat`, and two monad structures on it. -/
def costSum : BindMonad (fun A => A × Nat) where
  ret a := (a, 0)
  bind m f := ((f m.1).1, m.2 + (f m.1).2)
  ret_bind _ _ := Prod.ext rfl (Nat.zero_add _)
  bind_ret _ := rfl
  bind_assoc _ _ _ := Prod.ext rfl (Nat.add_assoc _ _ _)

def costMax : BindMonad (fun A => A × Nat) where
  ret a := (a, 0)
  bind m f := ((f m.1).1, max m.2 (f m.1).2)
  ret_bind _ _ := Prod.ext rfl (Nat.zero_max _)
  bind_ret _ := Prod.ext rfl (Nat.max_zero _)
  bind_assoc _ _ _ := Prod.ext rfl (Nat.max_assoc _ _ _)

#guard costSum.bind (1, 3) (fun n => (n + 1, 5)) == (2, 8)
#guard costMax.bind (1, 3) (fun n => (n + 1, 5)) == (2, 5)
-- #endregion

/-! ## For the exercises -/

-- #region tree
inductive Tree (A : Type) where
  | leaf : A → Tree A
  | node : Tree A → Tree A → Tree A
deriving BEq, Repr

/-- Number the leaves from left to right, passing the counter by hand. -/
def labelPlain {A : Type} : Tree A → Nat → Tree Nat × Nat
  | .leaf _,   s => (.leaf s, s + 1)
  | .node l r, s =>
    let (l', s₁) := labelPlain l s
    let (r', s₂) := labelPlain r s₁
    (.node l' r', s₂)

def sample : Tree Char := .node (.node (.leaf 'x') (.leaf 'y')) (.leaf 'z')
#guard (labelPlain sample 0).1 == .node (.node (.leaf 0) (.leaf 1)) (.leaf 2)
-- #endregion

-- #region dice
/-- A toy random generator: the seed is the state. -/
def roll : State Nat Nat := fun seed =>
  let next := (5 * seed + 3) % 16
  (next % 6 + 1, next)
-- #endregion

-- #region cont
/-- A value that can only be used by telling it what to do next. -/
def Cont (R A : Type) : Type := (A → R) → R
-- #endregion

-- #region order-monad
/-- An order as a category (Lecture 3.1): one arrow for each true `m ≤ n`. -/
structure Up where
  val : Nat

instance : Category Up where
  Hom m n := PLift (m.val ≤ n.val)
  id _ := ⟨Nat.le_refl _⟩
  comp g f := ⟨Nat.le_trans f.down g.down⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- Round up to the next even number. -/
def roundUp (n : Nat) : Nat := n + n % 2
-- #endregion

-- #region components
/-- The components of `η` and `μ`, with their types written out: `(Id) A` as `A`, `(T ∘ T) A` as `T (T A)`. -/
def MonadOn.ret {C : Type u} [Category.{u, v} C] {T : Functor C C} (M : MonadOn T) (A : C) :
    A ⟶ T.obj A := M.η.app A
def MonadOn.join {C : Type u} [Category.{u, v} C] {T : Functor C C} (M : MonadOn T) (A : C) :
    T.obj (T.obj A) ⟶ T.obj A := M.μ.app A

section
variable {C : Type u} [Category.{u, v} C] {T : Functor C C} (M : MonadOn T)

theorem MonadOn.ret_nat {A B : C} (f : A ⟶ B) :
    T.map f ⊚ M.ret A = M.ret B ⊚ f := M.η.naturality f
theorem MonadOn.join_nat {A B : C} (f : A ⟶ B) :
    T.map f ⊚ M.join A = M.join B ⊚ T.map (T.map f) := M.μ.naturality f
theorem MonadOn.join_ret (A : C) :
    M.join A ⊚ M.ret (T.obj A) = 𝟙 (T.obj A) := M.left_unit A
theorem MonadOn.join_map_ret (A : C) :
    M.join A ⊚ T.map (M.ret A) = 𝟙 (T.obj A) := M.right_unit A
theorem MonadOn.join_join (A : C) :
    M.join A ⊚ M.join (T.obj A) = M.join A ⊚ T.map (M.join A) := M.assoc A
end
-- #endregion

-- #region kleisli
/-- The objects of the Kleisli category of `M`: those of `C`, under a new name. -/
structure Kl {C : Type u} [Category.{u, v} C] {T : Functor C C} (_M : MonadOn T) where
  of : C
-- #endregion

end Cats.I.L10_1
