/-
Lecture II 9.1: Lenses, as programs. Definitions used by the chapter and the exercises.
-/
import Cats.NatTrans
import Cats.Limits
namespace Cats.II.L9_1
open Cats

/-! ## The problem -/

-- #region records
structure Street where
  name   : String
  number : Nat
deriving Repr, DecidableEq

structure Address where
  street : Street
  city   : String
deriving Repr, DecidableEq

structure Person where
  name    : String
  address : Address
deriving Repr, DecidableEq

def ada : Person :=
  { name := "Ada", address := { street := { name := "Elm Road", number := 7 }, city := "Graz" } }
-- #endregion

-- #region by-hand
/-- A new person who lives in house `n` of the same street. -/
def moveTo (p : Person) (n : Nat) : Person :=
  { name := p.name,
    address :=
      { street := { name := p.address.street.name, number := n },
        city := p.address.city } }

/-- Read the number, change it, write it back. -/
def nextDoor (p : Person) : Person := moveTo p (p.address.street.number + 2)

#guard (nextDoor ada).address.street.number == 9
#guard (nextDoor ada).address.city == "Graz"        -- the rest is kept
#guard ada.address.street.number == 7               -- the old value is still there
-- #endregion

-- #region with
/-- The same function again. `{ x with f := v }` copies all fields of `x` except `f`. -/
def moveTo' (p : Person) (n : Nat) : Person :=
  { p with address := { p.address with street := { p.address.street with number := n } } }

/-- Lean lets you shorten the nested copies. -/
def moveTo'' (p : Person) (n : Nat) : Person := { p with address.street.number := n }

example : moveTo = moveTo' := rfl
example : moveTo = moveTo'' := rfl
-- #endregion

/-! ## Lenses -/

-- #region lens
/-- A way to read a part of type `A` in a whole of type `S`, and to replace it. -/
structure Lens (S A : Type) where
  get : S → A
  set : S → A → S
-- #endregion

-- #region three-lenses
def addressL : Lens Person Address where
  get p := p.address
  set p a := { p with address := a }

def streetL : Lens Address Street where
  get a := a.street
  set a s := { a with street := s }

def numberL : Lens Street Nat where
  get s := s.number
  set s n := { s with number := n }
-- #endregion

-- #region over
/-- Change the part with a function: read it, apply `f`, put the result back. -/
def Lens.over {S A : Type} (l : Lens S A) (f : A → A) : S → S :=
  fun s => l.set s (f (l.get s))
-- #endregion

-- #region comp
/-- First go into `S` with `l`, then into the part with `m`. -/
def Lens.comp {S A B : Type} (l : Lens S A) (m : Lens A B) : Lens S B where
  get s   := m.get (l.get s)
  set s b := l.set s (m.set (l.get s) b)

/-- `l ⋙ m` is read like a path, from the whole to the part. -/
infixr:75 " ⋙ " => Lens.comp
-- #endregion

-- #region solved
def houseL : Lens Person Nat := addressL ⋙ streetL ⋙ numberL

#guard houseL.get ada == 7
#guard houseL.set ada 8 == moveTo ada 8
#guard houseL.over (· + 2) ada == nextDoor ada

example : houseL.set = moveTo := rfl        -- the function that we wrote by hand
-- #endregion

/-! ## One function instead of two -/

-- #region store
/-- A table with one entry for each `a`, and a chosen `a`. (The `Store` of II 7.2.) -/
def Store (A X : Type) : Type := (A → X) × A

def Lens.toStore {S A : Type} (l : Lens S A) : S → Store A S :=
  fun s => (l.set s, l.get s)

def ofStore {S A : Type} (look : S → Store A S) : Lens S A where
  get s := (look s).2
  set s := (look s).1

example {S A : Type} (l : Lens S A) : ofStore l.toStore = l := rfl
example {S A : Type} (look : S → Store A S) : (ofStore look).toStore = look := rfl
-- #endregion

/-! ## The laws -/

-- #region laws
/-- Write back what you read: nothing changes. -/
def Lens.GetPut {S A : Type} (l : Lens S A) : Prop := ∀ s, l.set s (l.get s) = s
/-- Read what you wrote: you get it back. -/
def Lens.PutGet {S A : Type} (l : Lens S A) : Prop := ∀ s a, l.get (l.set s a) = a
/-- Write twice: the second one wins, and the first leaves no trace. -/
def Lens.PutPut {S A : Type} (l : Lens S A) : Prop := ∀ s a b, l.set (l.set s a) b = l.set s b

structure Lens.Lawful {S A : Type} (l : Lens S A) : Prop where
  getPut : l.GetPut
  putGet : l.PutGet
  putPut : l.PutPut
-- #endregion

-- #region number-lawful
/-- For a field of a record, all three laws hold by computation. -/
theorem numberL_lawful : numberL.Lawful := ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩
theorem streetL_lawful : streetL.Lawful := ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩
theorem addressL_lawful : addressL.Lawful := ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩
-- #endregion

/-! ### Three wrong lenses -/

-- #region account
structure Account where
  email    : String
  verified : Bool
deriving Repr, DecidableEq

/-- A new email address has to be verified again. -/
def emailL : Lens Account String where
  get x := x.email
  set _ e := { email := e, verified := false }

theorem emailL_only_getPut_fails : ¬ emailL.GetPut ∧ emailL.PutGet ∧ emailL.PutPut := by
  refine ⟨fun h => ?_, fun _ _ => rfl, fun _ _ _ => rfl⟩
  have := h { email := "ada@example.org", verified := true }
  exact absurd this (by decide)
-- #endregion

-- #region volume
/-- A loudspeaker. Its volume is at most 10. -/
structure Speaker where
  volume : Nat
  small  : volume ≤ 10

theorem Speaker.ext {x y : Speaker} (h : x.volume = y.volume) : x = y := by
  cases x; cases y; cases h; rfl

/-- Numbers that are too large are cut down to 10. -/
def volumeL : Lens Speaker Nat where
  get x := x.volume
  set _ v := ⟨min v 10, Nat.min_le_right v 10⟩

theorem volumeL_only_putGet_fails : volumeL.GetPut ∧ ¬ volumeL.PutGet ∧ volumeL.PutPut := by
  refine ⟨fun s => Speaker.ext (Nat.min_eq_left s.small), fun h => ?_, fun _ _ _ => rfl⟩
  have : (10 : Nat) = 15 := h ⟨3, by decide⟩ 15
  exact absurd this (by decide)
-- #endregion

-- #region counted
/-- A document that counts how often its text was really changed. -/
structure Doc where
  text    : String
  changes : Nat
deriving Repr, DecidableEq

def textL : Lens Doc String where
  get d := d.text
  set d t := if t = d.text then d else { text := t, changes := d.changes + 1 }

theorem textL_only_putPut_fails : textL.GetPut ∧ textL.PutGet ∧ ¬ textL.PutPut := by
  refine ⟨fun d => ite_eq_left rfl, fun d t => ?_, fun h => ?_⟩
  · show (if t = d.text then d else { text := t, changes := d.changes + 1 } : Doc).text = t
    by_cases e : t = d.text
    · rw [ite_eq_left e]; exact e.symm
    · rw [ite_eq_right e]
  · have := h { text := "a", changes := 0 } "b" "c"
    exact absurd this (by decide)
-- #endregion

/-! ## A focus and a rest -/

-- #region split-lens
/-- Whoever can take `S` apart into an `A` and a rest `C`, and put it together again, has a lens. -/
def splitLens {S A C : Type} (apart : S → A × C) (together : A × C → S) : Lens S A where
  get s   := (apart s).1
  set s a := together (a, (apart s).2)

/-- It is lawful if the two functions are inverse to each other. -/
theorem splitLens_lawful {S A C : Type} (apart : S → A × C) (together : A × C → S)
    (h₁ : ∀ s, together (apart s) = s) (h₂ : ∀ p, apart (together p) = p) :
    (splitLens apart together).Lawful where
  getPut s := h₁ s
  putGet s a := congrArg Prod.fst (h₂ (a, (apart s).2))
  putPut s a b := by
    show together (b, (apart (together (a, (apart s).2))).2) = together (b, (apart s).2)
    rw [h₂]
-- #endregion

-- #region rest
/-- The rest: a whole with a hole. It is a function `A → S` that is `set s` for some `s`. -/
def Rest {S A : Type} (l : Lens S A) : Type := { fill : A → S // ∃ s, fill = l.set s }

def Lens.apart {S A : Type} (l : Lens S A) (s : S) : A × Rest l := (l.get s, ⟨l.set s, s, rfl⟩)
def Lens.together {S A : Type} (l : Lens S A) (p : A × Rest l) : S := p.2.1 p.1

/-- Take apart, put together: this is the law GetPut. -/
theorem together_apart {S A : Type} (l : Lens S A) (h : l.Lawful) (s : S) :
    l.together (l.apart s) = s := h.getPut s

/-- Put together, take apart: these are the laws PutGet and PutPut. -/
theorem apart_together {S A : Type} (l : Lens S A) (h : l.Lawful) (p : A × Rest l) :
    l.apart (l.together p) = p := by
  obtain ⟨a, fill, s, rfl⟩ := p
  apply Prod.ext
  · exact h.putGet s a
  · exact Subtype.ext (funext fun b => h.putPut s a b)
-- #endregion

-- #region parity
/-- No record has a field for this: whether a number is odd. The rest is `n / 2`. -/
def oddL : Lens Nat Bool where
  get n := n % 2 == 1
  set n b := 2 * (n / 2) + b.toNat

theorem oddL_lawful : oddL.Lawful where
  getPut n := by
    show 2 * (n / 2) + (n % 2 == 1).toNat = n
    rcases Nat.mod_two_eq_zero_or_one n with h | h <;> rw [h] <;> simp <;> omega
  putGet n b := by
    show ((2 * (n / 2) + b.toNat) % 2 == 1) = b
    cases b <;> simp <;> omega
  putPut n a b := by
    show 2 * ((2 * (n / 2) + a.toNat) / 2) + b.toNat = 2 * (n / 2) + b.toNat
    cases a <;> simp <;> omega

#guard (List.range 6).map oddL.get == [false, true, false, true, false, true]
#guard oddL.set 6 true == 7
-- #endregion

-- #region xor
/-- Focus: do the two switches differ? Two lenses with the same `get`. -/
def moveSecond : Lens (Bool × Bool) Bool where
  get p := p.1 ^^ p.2
  set p c := (p.1, p.1 ^^ c)

def moveFirst : Lens (Bool × Bool) Bool where
  get p := p.1 ^^ p.2
  set p c := (c ^^ p.2, p.2)

theorem moveSecond_lawful : moveSecond.Lawful where
  getPut := fun (a, b) => by cases a <;> cases b <;> rfl
  putGet := fun (a, b) c => by cases a <;> cases c <;> rfl
  putPut := fun _ _ _ => rfl

theorem moveFirst_lawful : moveFirst.Lawful where
  getPut := fun (a, b) => by cases a <;> cases b <;> rfl
  putGet := fun (a, b) c => by cases b <;> cases c <;> rfl
  putPut := fun _ _ _ => rfl

theorem same_get : moveSecond.get = moveFirst.get := rfl
theorem other_set : moveSecond.set (true, false) false ≠ moveFirst.set (true, false) false := by decide
-- #endregion

/-! ## Lenses are the arrows of a category -/

-- #region comp-lawful
theorem comp_lawful {S A B : Type} {l : Lens S A} {m : Lens A B} (hl : l.Lawful) (hm : m.Lawful) :
    (l ⋙ m).Lawful where
  getPut s :=
    calc l.set s (m.set (l.get s) (m.get (l.get s)))
      _ = l.set s (l.get s) := by rw [hm.getPut]
      _ = s                 := hl.getPut s
  putGet s b :=
    calc m.get (l.get (l.set s (m.set (l.get s) b)))
      _ = m.get (m.set (l.get s) b) := by rw [hl.putGet]
      _ = b                         := hm.putGet _ b
  putPut s b c :=
    calc l.set (l.set s (m.set (l.get s) b)) (m.set (l.get (l.set s (m.set (l.get s) b))) c)
      _ = l.set (l.set s (m.set (l.get s) b)) (m.set (m.set (l.get s) b) c) := by rw [hl.putGet]
      _ = l.set (l.set s (m.set (l.get s) b)) (m.set (l.get s) c)           := by rw [hm.putPut]
      _ = l.set s (m.set (l.get s) c)                                       := hl.putPut _ _ _
-- #endregion

-- #region lens-id
/-- The part is the whole. -/
def Lens.id (S : Type) : Lens S S where
  get s   := s
  set _ a := a

theorem id_lawful (S : Type) : (Lens.id S).Lawful := ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩
-- #endregion

-- #region lens-category
/-- The objects are types once more. The wrapper keeps this category apart from `Type`. -/
structure LensCat where
  type : Type

/-- An arrow `S ⟶ A` is a lawful lens from `S` to `A`. `f.1` is the lens, `f.2` the proof. -/
instance : Category LensCat where
  Hom S A := { l : Lens S.type A.type // l.Lawful }
  id S := ⟨Lens.id S.type, id_lawful S.type⟩
  comp m l := ⟨l.1 ⋙ m.1, comp_lawful l.2 m.2⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl
-- #endregion

-- #region forget-set
/-- Keep `get`, forget `set`. -/
def getF : Functor LensCat Type where
  obj S := S.type
  map l := l.1.get
  map_id _ := rfl
  map_comp _ _ := rfl
-- #endregion

/-! ## Lenses that change a type -/

-- #region plens
/-- Reading takes an `A` out of an `S`. Writing puts a `B` in its place, and the whole becomes a `T`. -/
structure PLens (S T A B : Type) where
  get : S → A
  set : S → B → T

def PLens.over {S T A B : Type} (l : PLens S T A B) (f : A → B) : S → T :=
  fun s => l.set s (f (l.get s))

/-- The old kind: nothing changes its type. -/
def Lens.toPLens {S A : Type} (l : Lens S A) : PLens S S A A := ⟨l.get, l.set⟩
-- #endregion

-- #region order
structure Order (Q : Type) where
  article  : String
  quantity : Q
deriving Repr

def quantityP {Q R : Type} : PLens (Order Q) (Order R) Q R where
  get o   := o.quantity
  set o r := { article := o.article, quantity := r }

/-- As typed into the form, and after reading the text as a number. -/
def raw : Order String := { article := "lamp", quantity := "12" }
def parsed : Order (Option Nat) := quantityP.over String.toNat? raw

#guard parsed.quantity == some 12
-- #endregion

/-! ## The van Laarhoven form -/

-- #region same-code
/-- A change that may fail. -/
def tryChange {S A : Type} (l : Lens S A) (k : A → Option A) : S → Option S :=
  fun s => (k (l.get s)).map (l.set s)

/-- A change with several possible results. -/
def allChanges {S A : Type} (l : Lens S A) (k : A → List A) : S → List S :=
  fun s => (k (l.get s)).map (l.set s)
-- #endregion

-- #region lift
/-- One program for all of them. `F.obj` is the container, `F.map` its `map`. -/
def Lens.lift {S A : Type} (l : Lens S A) (F : Functor Type Type) (k : A → F.obj A) : S → F.obj S :=
  fun s => F.map (l.set s) (k (l.get s))
-- #endregion

-- #region choose
/-- The container that is not there: `idF.obj A` is `A`. -/
abbrev idF : Functor Type Type := Functor.id Type
/-- The container that has no room: `(constF R).obj A` is `R`, and `map` does nothing. -/
abbrev constF (R : Type) : Functor Type Type := Functor.const Type R

example {S A : Type} (l : Lens S A) (s : S)            : l.lift (constF A) (fun a => a) s = l.get s    := rfl
example {S A : Type} (l : Lens S A) (s : S) (b : A)    : l.lift idF (fun _ => b) s        = l.set s b  := rfl
example {S A : Type} (l : Lens S A) (s : S) (f : A → A) : l.lift idF f s                  = l.over f s := rfl
-- #endregion

-- #region vl
/-- A van Laarhoven lens: for every functor `F`, a way to lift effects from the part to the whole. -/
structure VL (S A : Type) where
  run : (F : Functor Type Type) → (A → F.obj A) → S → F.obj S
  /-- It treats all functors alike: converting `F` into `G` may be done before or after. -/
  natural : ∀ {F G : Functor Type Type} (α : NatTrans F G) (k : A → F.obj A) (s : S),
    α.app S (run F k s) = run G (fun a => α.app A (k a)) s
-- #endregion

-- #region to-vl
def Lens.toVL {S A : Type} (l : Lens S A) : VL S A where
  run := l.lift
  natural {F G} α k s :=
    calc α.app S (F.map (l.set s) (k (l.get s)))
      _ = G.map (l.set s) (α.app A (k (l.get s))) :=      -- the square of `α` for the arrow `l.set s`
          (congrFun (α.naturality (A := A) (B := S) (l.set s)) (k (l.get s))).symm

def VL.toLens {S A : Type} (v : VL S A) : Lens S A where
  get s   := v.run (constF A) (fun a => a) s
  set s b := v.run idF (fun _ => b) s
-- #endregion

-- #region trip-one
/-- Pair, function, pair. No law is needed. -/
theorem toLens_toVL {S A : Type} (l : Lens S A) : l.toVL.toLens = l := rfl
-- #endregion

-- #region store-functor
/-- `Store A` is a functor: `map` acts on the entries of the table. -/
def storeF (A : Type) : Functor Type Type where
  obj X := Store A X
  map f := fun w => (fun a => f (w.1 a), w.2)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The handler that hides nothing: the position is `a`, and the table returns what you ask for. -/
def here {A : Type} (a : A) : Store A A := (fun b => b, a)

/-- Every handler `k` turns stores into `F`s: ask `k` at the position, then map the table. -/
def answer {A : Type} (F : Functor Type Type) (k : A → F.obj A) : NatTrans (storeF A) F where
  app X := fun w => F.map (w.1 : (A : Type) ⟶ X) (k w.2)
  naturality {X Y} f := by
    funext w
    exact (congrFun (F.map_comp f w.1) (k w.2)).symm
-- #endregion

-- #region determined
/-- One store determines the whole van Laarhoven lens. -/
theorem run_eq {S A : Type} (v : VL S A) (F : Functor Type Type) (k : A → F.obj A) (s : S) :
    v.run F k s = (answer F k).app S (v.run (storeF A) here s) := by
  -- the handler `k` is `here`, converted: mapping the identity changes nothing
  have hk : (fun a => (answer F k).app A (here a)) = k := by
    funext a
    exact congrFun (F.map_id A) (k a)
  calc v.run F k s
    _ = v.run F (fun a => (answer F k).app A (here a)) s := by rw [hk]
    _ = (answer F k).app S (v.run (storeF A) here s)     := (v.natural (answer F k) here s).symm
-- #endregion

-- #region trip-two
/-- Function, pair, function. Here naturality is used. -/
theorem run_toLens {S A : Type} (v : VL S A) (F : Functor Type Type) (k : A → F.obj A) (s : S) :
    v.toLens.toVL.run F k s = v.run F k s := by
  -- `get` reads the position of that store, and `set` reads its table
  have hg : v.toLens.get s = (v.run (storeF A) here s).2 := run_eq v (constF A) (fun a => a) s
  have hs : v.toLens.set s = (v.run (storeF A) here s).1 := by
    funext b
    exact run_eq v idF (fun _ => b) s
  show F.map (v.toLens.set s) (k (v.toLens.get s)) = _
  rw [hg, hs, run_eq v F k s]
  rfl
-- #endregion

-- #region compose
/-- The two composites agree. One functor law is all that is needed. -/
theorem lift_comp {S A B : Type} (l : Lens S A) (m : Lens A B) (F : Functor Type Type)
    (k : B → F.obj B) : (l ⋙ m).lift F k = (l.lift F ∘ m.lift F) k := by
  funext s
  exact congrFun (F.map_comp (l.set s) (m.set (l.get s))) (k (m.get (l.get s)))
-- #endregion

-- #region compose-order
example (F : Functor Type Type) (k : Nat → F.obj Nat) :
    houseL.lift F k = (addressL.lift F ∘ streetL.lift F ∘ numberL.lift F) k := by
  unfold houseL
  rw [lift_comp, Function.comp_apply, lift_comp]
  rfl
-- #endregion

/-! ### Without naturality -/

section Odd
open Classical

/-- Lists, as a functor. -/
def listF : Functor Type Type where
  obj := List
  map := List.map
  map_id _ := by funext xs; exact List.map_id xs
  map_comp g f := by funext xs; exact (List.map_map (g := g) (f := f) (l := xs)).symm

def fstL : Lens (Nat × Nat) Nat := ⟨fun p => p.1, fun p a => (a, p.2)⟩
def sndL : Lens (Nat × Nat) Nat := ⟨fun p => p.2, fun p a => (p.1, a)⟩

-- #region odd
/-- Focuses on the first number, except when it is asked with lists: then on the second. -/
noncomputable def odd (F : Functor Type Type) (k : Nat → F.obj Nat) : Nat × Nat → F.obj (Nat × Nat) :=
  if F = listF then sndL.lift F k else fstL.lift F k
-- #endregion

theorem idF_ne_listF : idF ≠ listF := by
  intro h
  have h1 : Unit = List Unit := congrArg (fun F : Functor Type Type => F.obj Unit) h
  have h2 : ∀ x y : Unit, x = y := fun _ _ => rfl
  rw [h1] at h2
  exact absurd (h2 [] [()]) (by simp)

theorem constF_ne_listF : constF Nat ≠ listF := by
  intro h
  have h1 : Nat = List Empty := congrArg (fun F : Functor Type Type => F.obj Empty) h
  have h2 : ∀ x y : List Empty, x = y := by
    intro x y
    cases x with
    | nil => cases y with
      | nil => rfl
      | cons e _ => exact e.elim
    | cons e _ => exact e.elim
  rw [← h1] at h2
  exact absurd (h2 0 1) (by decide)

-- #region odd-results
/-- Asked with `Const` and `Id`, it looks like the lens on the first number ... -/
theorem odd_get (p : Nat × Nat) : odd (constF Nat) (fun a => a) p = p.1 := by
  simp only [odd, ite_eq_right constF_ne_listF]; rfl
theorem odd_set (p : Nat × Nat) (b : Nat) : odd idF (fun _ => b) p = (b, p.2) := by
  simp only [odd, ite_eq_right idF_ne_listF]; rfl
/-- ... but with lists it does something else. So `get` and `set` do not determine it. -/
theorem odd_list : odd listF (fun a => [a, a + 1]) (10, 20) = [(10, 20), (10, 21)] := by
  simp only [odd, ite_true]; rfl
theorem fst_list : fstL.lift listF (fun a => [a, a + 1]) (10, 20) = [(10, 20), (11, 20)] := rfl
-- #endregion
end Odd

/-! ## For the exercises -/

-- #region sloppy
/-- A composite that does not look at the old part. It fills in a standard part `a₀`. -/
def sloppy {S A B : Type} (a₀ : A) (l : Lens S A) (m : Lens A B) : Lens S B where
  get s   := m.get (l.get s)
  set s b := l.set s (m.set a₀ b)
-- #endregion

end Cats.II.L9_1
