/-
Lecture III 5.2: Lawvere theories. Definitions used by the chapter and the exercises.
`Pow`, `pair`, `triple`, `Signature`, `Presentation` are from III 5.1, `Mon`, `fold` from II 3.2.
Lecture III 7.2 uses `LawvereTheory`, `monTheory`, `Model` and `Model.act`.
-/
import Cats.NatTrans
import Cats.II.L3_2.Defs
import Cats.III.L5_1.Defs
namespace Cats.III.L5_2
open Cats
open Cats.II.L3_2 (Mon MonHom fold fold_append lists natAdd natMul boolAnd)
open Cats.III.L5_1 (Pow none' one' pair triple pow_zero pow_one pow_two
  Signature Law Presentation monoids monSig monOps mon_is_model e' mul' eval_mul eval_one)

universe u v

/-! ## Powers, by arrows -/

-- #region is-power
/-- `p`, with the `n` arrows `π`, is an `n`-th power of `x`: a family of `n` arrows into `x`
is the same as one arrow into `p`. This makes sense in every category. -/
structure IsPower {C : Type u} [Category.{u, v} C] {n : Nat} (x p : C) (π : Fin n → (p ⟶ x)) where
  tuple : {a : C} → (Fin n → (a ⟶ x)) → (a ⟶ p)
  proj_tuple : ∀ {a : C} (f : Fin n → (a ⟶ x)) (i : Fin n), π i ⊚ tuple f = f i
  unique : ∀ {a : C} (h k : a ⟶ p), (∀ i, π i ⊚ h = π i ⊚ k) → h = k
-- #endregion

-- #region set-power
/-- In sets, `Xⁿ` with "read place `i`" is a power. -/
def powIsPower (X : Type) (n : Nat) : IsPower (C := Type) X (Pow X n) (fun i v => v i) where
  tuple f := fun a i => f i a
  proj_tuple _ _ := rfl
  unique _ _ e := funext fun a => funext fun i => congrFun (e i) a
-- #endregion

/-! ## The skeleton of finite sets -/

-- #region skeleton
/-- The chosen finite sets: for each number `n` the one set `{0, …, n-1}`. -/
structure FinSk where
  size : Nat

/-- All functions between the chosen sets are kept. -/
instance finSkCategory : Category FinSk where
  Hom m n  := Fin m.size → Fin n.size
  id _     := fun i => i
  comp g f := fun i => g (f i)
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl
-- #endregion

-- #region wiring
/-- What a function between places does to a tuple, in any set: output `i` is connected
to input `f i`. The function goes from outputs to inputs, the data the other way. -/
def rewire {X : Type} {m n : Nat} (f : Fin n → Fin m) (v : Pow X m) : Pow X n := fun i => v (f i)

def swap : Fin 2 → Fin 2 := fun | 0 => 1 | 1 => 0

example : rewire swap (pair 'a' 'b') = pair 'b' 'a' := funext fun | 0 => rfl | 1 => rfl
example (i : Fin 2) : rewire (fun _ : Fin 2 => 0) (one' 'a') i = 'a' := rfl      -- duplicate
example : rewire (fun _ : Fin 1 => 2) (triple 'a' 'b' 'c') 0 = 'c' := rfl        -- a projection

/-- The powers of a set are a functor from the *opposite* of the skeleton. -/
def tower (X : Type) : Functor (Op FinSk) Type where
  obj n := Pow X n.unop.size
  map f := rewire f
  map_id _ := rfl
  map_comp _ _ := rfl
-- #endregion

/-! ## Lawvere theories -/

-- #region theory
/-- A Lawvere theory. Its objects are the numbers `0, 1, 2, …`, so only the arrows are listed. -/
structure LawvereTheory where
  -- a category with the objects 0, 1, 2, …
  Arr     : Nat → Nat → Type
  one     : (n : Nat) → Arr n n
  after   : {k m n : Nat} → Arr m n → Arr k m → Arr k n
  one_after : ∀ {m n} (f : Arr m n), after (one n) f = f
  after_one : ∀ {m n} (f : Arr m n), after f (one m) = f
  assoc   : ∀ {j k m n} (h : Arr m n) (g : Arr k m) (f : Arr j k),
              after (after h g) f = after h (after g f)
  -- the common part: every function between places gives an arrow in the other direction
  wire    : {m n : Nat} → (Fin n → Fin m) → Arr m n
  wire_id : ∀ n, wire (fun i : Fin n => i) = one n
  wire_after : ∀ {k m n} (g : Fin n → Fin m) (f : Fin m → Fin k),
              wire (fun i => f (g i)) = after (wire g) (wire f)
  -- n is the n-th power of 1, with these wires as projections
  tuple   : {m n : Nat} → (Fin n → Arr m 1) → Arr m n
  proj_tuple : ∀ {m n} (f : Fin n → Arr m 1) (i : Fin n), after (wire fun _ : Fin 1 => i) (tuple f) = f i
  unique  : ∀ {m n} (h k : Arr m n),
              (∀ i, after (wire fun _ : Fin 1 => i) h = after (wire fun _ : Fin 1 => i) k) → h = k
-- #endregion

namespace LawvereTheory
variable (T : LawvereTheory)

-- #region theory-category
/-- The object `n` of the theory `T`. The wrapper tells Lean which theory is meant. -/
structure Ob (T : LawvereTheory) where
  n : Nat

instance category : Category T.Ob where
  Hom a b := T.Arr a.n b.n
  id a := T.one a.n
  comp := T.after
  id_comp := T.one_after
  comp_id := T.after_one
  assoc := T.assoc

/-- The projections, and the proof that `n` is the `n`-th power of `1`. -/
def proj {n : Nat} (i : Fin n) : T.Arr n 1 := T.wire fun _ => i

def isPower (n : Nat) : IsPower (C := T.Ob) ⟨1⟩ ⟨n⟩ (fun i => T.proj i) where
  tuple := T.tuple
  proj_tuple := T.proj_tuple
  unique := T.unique
-- #endregion

-- #region i-l
/-- The functor from the common part into the theory. On objects it changes nothing. -/
def I : Functor (Op FinSk) T.Ob where
  obj n := ⟨n.unop.size⟩
  map f := T.wire f
  map_id n := T.wire_id n.unop.size
  map_comp g f := T.wire_after g f
-- #endregion

theorem tuple_after {k m n : Nat} (f : Fin n → T.Arr m 1) (g : T.Arr k m) :
    T.after (T.tuple f) g = T.tuple fun i => T.after (f i) g :=
  T.unique _ _ fun i => by rw [← T.assoc, T.proj_tuple, T.proj_tuple]

end LawvereTheory

/-! ## Models -/

-- #region model
/-- A model: a functor to sets that sends the powers of the theory to powers of sets.
The images of the projections must be the projections of a power. -/
structure Model (T : LawvereTheory) where
  F      : Functor T.Ob Type
  powers : (n : Nat) → IsPower (C := Type) (F.obj ⟨1⟩) (F.obj ⟨n⟩) (fun i => F.map (T.proj i))
-- #endregion

namespace Model
variable {T : LawvereTheory} (M : Model T)

-- #region carrier
/-- The carrier is the image of the object 1. -/
abbrev Carrier : Type := M.F.obj ⟨1⟩

/-- `n` elements of the carrier, packed into one element of the image of `n`. And back. -/
def pack {n : Nat} (v : Pow M.Carrier n) : M.F.obj ⟨n⟩ :=
  (M.powers n).tuple (a := Unit) (fun i _ => v i) ()
def places {n : Nat} (p : M.F.obj ⟨n⟩) : Pow M.Carrier n := fun i => M.F.map (T.proj i) p

/-- What an arrow `n → 1` of the theory does to `n` elements of the carrier. -/
def act {n : Nat} (t : T.Arr n 1) (v : Pow M.Carrier n) : M.Carrier := M.F.map t (M.pack v)
-- #endregion

-- #region pack-places
/-- "Up to isomorphism": the two are inverse to each other, for every `n`. -/
theorem places_pack {n : Nat} (v : Pow M.Carrier n) : M.places (M.pack v) = v :=
  funext fun i => congrFun ((M.powers n).proj_tuple (a := Unit) (fun i _ => v i) i) ()

theorem pack_places {n : Nat} (p : M.F.obj ⟨n⟩) : M.pack (M.places p) = p :=
  congrFun ((M.powers n).unique (a := Unit) (fun _ => M.pack (M.places p)) (fun _ => p)
    fun i => funext fun _ => congrFun (M.places_pack (M.places p)) i) ()
-- #endregion

-- #region act-laws
/-- A projection of the theory picks a place, in every model. -/
theorem act_proj {n : Nat} (i : Fin n) (v : Pow M.Carrier n) : M.act (T.proj i) v = v i :=
  congrFun (M.places_pack v) i

/-- Composing in the theory is composing operations: compute the `m` inputs of `t` first. -/
theorem act_after {n m : Nat} (t : T.Arr m 1) (g : T.Arr n m) (v : Pow M.Carrier n) :
    M.act (T.after t g) v = M.act t (fun i => M.act (T.after (T.proj i) g) v) := by
  have inner : M.F.map g (M.pack v) = M.pack (fun i => M.act (T.after (T.proj i) g) v) := by
    rw [← M.pack_places (M.F.map g (M.pack v))]
    exact congrArg M.pack (funext fun i =>
      (congrFun (M.F.map_comp (A := ⟨n⟩) (B := ⟨m⟩) (X := ⟨1⟩) (T.proj i) g) (M.pack v)).symm)
  have split := congrFun (M.F.map_comp (A := ⟨n⟩) (B := ⟨m⟩) (X := ⟨1⟩) t g) (M.pack v)
  exact split.trans (congrArg (M.F.map (A := ⟨m⟩) (B := ⟨1⟩) t) inner)
-- #endregion

end Model

/-! ## The theory of monoids -/

-- #region mon-theory
/-- Words in `n` letters. The letters are the numbers `0, …, n-1`. -/
abbrev Word (n : Nat) : Type := List (Fin n)

/-- Put the word `g i` in the place of every letter `i`. -/
abbrev plug {m n : Nat} (w : Word m) (g : Fin m → Word n) : Word n := w.flatMap g

theorem plug_letters {n : Nat} (w : Word n) : plug w (fun i => [i]) = w := by
  induction w with
  | nil => rfl
  | cons i w ih => exact congrArg (i :: ·) ih

/-- An arrow `m → n` is a list of `n` words in `m` letters. Composition is substitution. -/
def monTheory : LawvereTheory where
  Arr m n    := Fin n → Word m
  one _      := fun i => [i]
  after g f  := fun i => plug (g i) f
  one_after f := funext fun i => List.append_nil (f i)
  after_one f := funext fun i => plug_letters (f i)
  assoc h g f := funext fun i => List.flatMap_assoc
  wire f     := fun i => [f i]
  wire_id _  := rfl
  wire_after _ _ := rfl
  tuple f    := fun i => f i 0
  proj_tuple f i := funext fun | 0 => List.append_nil (f i 0)
  unique h k e := funext fun i => by
    have at0 := congrFun (e i) 0
    exact (List.append_nil (h i)).symm.trans (at0.trans (List.append_nil (k i)))
-- #endregion

-- #region mon-arrows
/-- One word is an arrow into `1`. -/
def word {n : Nat} (w : Word n) : monTheory.Arr n 1 := fun _ => w

def unitArr : monTheory.Arr 0 1 := word []          -- the empty word
def mulArr  : monTheory.Arr 2 1 := word [0, 1]      -- x · y

/-- The two arrows 3 → 2 of associativity, as pairs of words in the letters 0, 1, 2. -/
def mulId : monTheory.Arr 3 2 := fun | 0 => [0, 1] | 1 => [2]     -- (x · y, z)
def idMul : monTheory.Arr 3 2 := fun | 0 => [0] | 1 => [1, 2]     -- (x, y · z)

example : monTheory.after mulArr mulId = word [0, 1, 2] := rfl
example : monTheory.after mulArr idMul = word [0, 1, 2] := rfl

/-- Associativity is not demanded. The two composites are the same word. -/
theorem assoc_in_theory : monTheory.after mulArr mulId = monTheory.after mulArr idMul := rfl
-- #endregion

-- #region mon-units
/-- `(e, x)` and `(x, e)`, as arrows 1 → 2, and the unit laws. -/
def unitId : monTheory.Arr 1 2 := fun | 0 => [] | 1 => [0]
def idUnit : monTheory.Arr 1 2 := fun | 0 => [0] | 1 => []

theorem unit_left_in_theory  : monTheory.after mulArr unitId = monTheory.one 1 := by
  funext i; cases i using Fin.cases with | zero => rfl | succ i => exact i.elim0
theorem unit_right_in_theory : monTheory.after mulArr idUnit = monTheory.one 1 := by
  funext i; cases i using Fin.cases with | zero => rfl | succ i => exact i.elim0

/-- `x · y` and `y · x` are different arrows. The theory of monoids is not commutative. -/
def swapped : monTheory.Arr 2 1 := monTheory.after mulArr (monTheory.wire swap)

example : swapped = word [1, 0] := rfl
theorem not_commutative : swapped ≠ mulArr := fun h =>
  absurd (congrFun h 0) (by decide : ¬ ([1, 0] : Word 2) = [0, 1])
-- #endregion

/-! ## Monoid to model -/

-- #region fold-plug
/-- Substitute and evaluate, or evaluate the parts and use the answers as letters. -/
theorem fold_plug (M : Mon) {m n : Nat} (w : Word m) (g : Fin m → Word n) (v : Fin n → M.Carrier) :
    fold M v (plug w g) = fold M (fun i => fold M v (g i)) w := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    show fold M v (g i ++ plug w g) = M.mul (fold M v (g i)) _
    rw [fold_append, ih]
-- #endregion

-- #region model-of-mon
/-- A monoid is a model: `n` goes to `Mⁿ`, and a word is multiplied out. -/
def modelOfMon (M : Mon) : Model monTheory where
  F := {
    obj a := Pow M.Carrier a.n
    map f := fun v i => fold M v (f i)
    map_id _ := funext fun v => funext fun i => M.mul_one (v i)
    map_comp g f := funext fun v => funext fun i => fold_plug M (g i) f v }
  powers n := {
    tuple f := fun a i => f i a 0
    proj_tuple f i := funext fun a => funext fun | 0 => M.mul_one (f i a 0)
    unique h k e := funext fun a => funext fun i => by
      have at0 := congrFun (congrFun (e i) a) 0
      exact (M.mul_one _).symm.trans (at0.trans (M.mul_one _)) }
-- #endregion

-- #region model-examples
/-- The same arrows of the theory, in different models. -/
def value (M : Mon) {n : Nat} (w : Word n) (v : Pow M.Carrier n) : M.Carrier :=
  (modelOfMon M).F.map (A := ⟨n⟩) (B := ⟨1⟩) (word w) v 0

example : value natAdd [0, 1] (pair (3 : Nat) (2 : Nat)) = (5 : Nat) := rfl
example : value natMul [0, 1] (pair (3 : Nat) (2 : Nat)) = (6 : Nat) := rfl
example : value natMul [1, 0] (pair (3 : Nat) (2 : Nat)) = (6 : Nat) := rfl  -- the same
example : value (lists Char) [0, 1] (pair ['a'] ['b']) = ['a', 'b'] := rfl
example : value (lists Char) [1, 0] (pair ['a'] ['b']) = ['b', 'a'] := rfl
-- #endregion

/-! ## Model to monoid -/

section
variable (M : Model monTheory)

-- #region act-word
/-- `act` for words. Its two rules are all we need. -/
def actWord {n : Nat} (w : Word n) (v : Pow M.Carrier n) : M.Carrier := M.act (word w) v

theorem act_letter {n : Nat} (i : Fin n) (v : Pow M.Carrier n) : actWord M [i] v = v i :=
  M.act_proj i v

theorem act_plug {m n : Nat} (w : Word m) (g : Fin m → Word n) (v : Pow M.Carrier n) :
    actWord M (plug w g) v = actWord M w (fun i => actWord M (g i) v) := by
  have h := M.act_after (word w) (show monTheory.Arr n m from g) v
  have parts : ∀ i,
      monTheory.after (monTheory.proj i) (show monTheory.Arr n m from g) = word (g i) :=
    fun i => funext fun _ => List.append_nil (g i)
  simp only [parts] at h
  exact h
-- #endregion

/-- The three laws: each is an equation between two words, sent through the functor. -/
theorem model_one_mul (x : M.Carrier) : actWord M [0, 1] (pair (actWord M [] none') x) = x := by
  have h := act_plug M [0, 1] (pair [] [0]) (one' x)            -- the word e · x is the word x
  have inputs : (fun i => actWord M (pair [] [0] i) (one' x)) = pair (actWord M [] none') x := by
    rw [pow_two (fun i => actWord M (pair [] [0] i) (one' x))]
    exact congr (congrArg pair (act_plug M (m := 0) [] none' (one' x) |>.trans
      (congrArg _ (pow_zero _)))) (act_letter M 0 (one' x))
  rw [inputs] at h
  exact h.symm.trans (act_letter M 0 (one' x))

theorem model_mul_one (x : M.Carrier) : actWord M [0, 1] (pair x (actWord M [] none')) = x := by
  have h := act_plug M [0, 1] (pair [0] []) (one' x)
  have inputs : (fun i => actWord M (pair [0] [] i) (one' x)) = pair x (actWord M [] none') := by
    rw [pow_two (fun i => actWord M (pair [0] [] i) (one' x))]
    exact congr (congrArg pair (act_letter M 0 (one' x))) (act_plug M (m := 0) [] none' (one' x)
      |>.trans (congrArg _ (pow_zero _)))
  rw [inputs] at h
  exact h.symm.trans (act_letter M 0 (one' x))

theorem model_assoc (x y z : M.Carrier) :
    actWord M [0, 1] (pair (actWord M [0, 1] (pair x y)) z)
      = actWord M [0, 1] (pair x (actWord M [0, 1] (pair y z))) := by
  have two : ∀ i j : Fin 3, actWord M [i, j] (triple x y z)
      = actWord M [0, 1] (pair (triple x y z i) (triple x y z j)) := fun i j => by
    have h := act_plug M [0, 1] (pair [i] [j]) (triple x y z)
    rw [pow_two (fun k => actWord M (pair [i] [j] k) (triple x y z))] at h
    exact h.trans (congrArg _ (congr (congrArg pair (act_letter M i _)) (act_letter M j _)))
  have left := act_plug M [0, 1] (pair [0, 1] [2]) (triple x y z)      -- both are the word x·y·z
  have right := act_plug M [0, 1] (pair [0] [1, 2]) (triple x y z)
  rw [pow_two (fun k => actWord M (pair [0, 1] [2] k) (triple x y z))] at left
  rw [pow_two (fun k => actWord M (pair [0] [1, 2] k) (triple x y z))] at right
  have l := left.trans (congrArg _ (congr (congrArg pair (two 0 1)) (act_letter M 2 _)))
  have r := right.trans (congrArg _ (congr (congrArg pair (act_letter M 0 _)) (two 1 2)))
  exact l.symm.trans r

-- #region mon-of-model
/-- Every model is a monoid. The unit is the empty word, the product is the word `x·y`. -/
def monOfModel : Mon where
  Carrier := M.Carrier
  one     := actWord M [] none'
  mul x y := actWord M [0, 1] (pair x y)
  one_mul := model_one_mul M        -- both sides are the word x
  mul_one := model_mul_one M        -- both sides are the word x
  mul_assoc := model_assoc M        -- both sides are the word x·y·z
-- #endregion

-- #region act-is-fold
/-- In every model, a word is multiplied out with the product of its monoid.
So the model is settled by the carrier, the unit and the product. -/
theorem act_is_fold {n : Nat} (w : Word n) (v : Pow M.Carrier n) :
    actWord M w v = fold (monOfModel M) v w := by
  induction w with
  | nil => exact (act_plug M (m := 0) [] none' v).trans (congrArg _ (pow_zero _))
  | cons i w ih =>
    have h := act_plug M [0, 1] (pair [i] w) v                    -- i :: w is [i] times w
    have e : plug [0, 1] (pair [i] w) = i :: w := congrArg (i :: ·) (List.append_nil w)
    rw [e, pow_two (fun k => actWord M (pair [i] w k) v)] at h
    exact h.trans (congrArg _ (congr (congrArg pair (act_letter M i v)) ih))
-- #endregion
end

-- #region mon-round-trip
/-- From a monoid to its model and back: the same product and the same unit. -/
theorem round_mul (M : Mon) (x y : M.Carrier) :
    (monOfModel (modelOfMon M)).mul (one' x) (one' y) 0 = M.mul x y :=
  congrArg (M.mul x) (M.mul_one y)
theorem round_one (M : Mon) : (monOfModel (modelOfMon M)).one 0 = M.one := rfl
-- #endregion

/-! ## Arrows of models -/

-- #region hom-of-nat
/-- An arrow of models is a natural transformation. At each `n` it works place by place … -/
theorem nat_places {T : LawvereTheory} {M N : Model T} (α : NatTrans M.F N.F) {n : Nat}
    (v : Pow M.Carrier n) : α.app ⟨n⟩ (M.pack v) = N.pack (fun i => α.app ⟨1⟩ (v i)) := by
  rw [← N.pack_places (α.app ⟨n⟩ (M.pack v))]
  refine congrArg N.pack (funext fun i => ?_)
  have square := congrFun (α.naturality (A := ⟨n⟩) (B := ⟨1⟩) (T.proj i)) (M.pack v)
  exact square.trans (congrArg (α.app ⟨1⟩) (M.act_proj i v))

/-- … so the function on the carriers respects every operation of the theory. -/
theorem nat_act {T : LawvereTheory} {M N : Model T} (α : NatTrans M.F N.F) {n : Nat}
    (t : T.Arr n 1) (v : Pow M.Carrier n) :
    α.app ⟨1⟩ (M.act t v) = N.act t (fun i => α.app ⟨1⟩ (v i)) := by
  have square := congrFun (α.naturality (A := ⟨n⟩) (B := ⟨1⟩) t) (M.pack v)
  exact square.symm.trans (congrArg (N.F.map (A := ⟨n⟩) (B := ⟨1⟩) t) (nat_places α v))
-- #endregion

-- #region nat-of-hom
/-- And a homomorphism of monoids, used in every place, is a natural transformation. -/
theorem hom_fold {M N : Mon} (h : MonHom M N) {n : Nat} (v : Pow M.Carrier n) (w : Word n) :
    h.toFun (fold M v w) = fold N (fun i => h.toFun (v i)) w := by
  induction w with
  | nil => exact h.map_one
  | cons i w ih => exact (h.map_mul _ _).trans (congrArg _ ih)

def natOfHom {M N : Mon} (h : MonHom M N) : NatTrans (modelOfMon M).F (modelOfMon N).F where
  app _ v := fun i => h.toFun (v i)
  naturality f := funext fun v => funext fun i => (hom_fold h v (f i)).symm
-- #endregion

/-! ## Other theories -/

-- #region bare-theory
/-- The theory without operations of its own: the opposite of the skeleton itself. -/
def bareTheory : LawvereTheory where
  Arr m n    := Fin n → Fin m
  one _      := fun i => i
  after g f  := fun i => f (g i)
  one_after _ := rfl
  after_one _ := rfl
  assoc _ _ _ := rfl
  wire f     := f
  wire_id _  := rfl
  wire_after _ _ := rfl
  tuple f    := fun i => f i 0
  proj_tuple _ _ := funext fun | 0 => rfl
  unique _ _ e := funext fun i => congrFun (e i) 0

/-- Its models are the sets, each with its tower of powers. -/
def modelOfSet (X : Type) : Model bareTheory where
  F := { obj a := Pow X a.n, map f := rewire f, map_id _ := rfl, map_comp _ _ := rfl }
  powers n := {
    tuple f := fun a i => f i a 0
    proj_tuple _ _ := funext fun _ => funext fun | 0 => rfl
    unique h k e := funext fun a => funext fun i => congrFun (congrFun (e i) a) 0 }
-- #endregion

-- #region free-model
/-- The arrows out of a fixed `n` are a model: the free one on `n` generators. -/
def freeModel (T : LawvereTheory) (n : Nat) : Model T where
  F := {
    obj a := T.Arr n a.n
    map f := fun g => T.after f g
    map_id _ := funext fun g => T.one_after g
    map_comp h f := funext fun g => T.assoc h f g }
  powers m := {
    tuple f := fun a => T.tuple fun i => f i a
    proj_tuple f i := funext fun a => T.proj_tuple _ i
    unique h k e := funext fun a => T.unique _ _ fun i => congrFun (e i) a }
-- #endregion

-- #region one-point
/-- A set with one element is a model of every theory. -/
def onePoint (T : LawvereTheory) : Model T where
  F := { obj _ := Unit, map _ := fun _ => (), map_id _ := rfl, map_comp _ _ := rfl }
  powers _ := { tuple _ := fun _ => (), proj_tuple _ _ := rfl, unique _ _ _ := funext fun _ => rfl }

/-- Two models give a third one, on the pairs. -/
def both {T : LawvereTheory} (M N : Model T) : Model T where
  F := {
    obj a := M.F.obj a × N.F.obj a
    map f := fun p => (M.F.map f p.1, N.F.map f p.2)
    map_id a := by rw [M.F.map_id, N.F.map_id]; rfl
    map_comp g f := by rw [M.F.map_comp, N.F.map_comp]; rfl }
  powers n := {
    tuple f := fun a =>
      ((M.powers n).tuple (fun i a => (f i a).1) a, (N.powers n).tuple (fun i a => (f i a).2) a)
    proj_tuple f i := funext fun a => Prod.ext
      (congrFun ((M.powers n).proj_tuple (fun i a => (f i a).1) i) a)
      (congrFun ((N.powers n).proj_tuple (fun i a => (f i a).2) i) a)
    unique h k e := funext fun a => Prod.ext
      (congrFun ((M.powers n).unique (fun a => (h a).1) (fun a => (k a).1)
        fun i => funext fun a => congrArg Prod.fst (congrFun (e i) a)) a)
      (congrFun ((N.powers n).unique (fun a => (h a).2) (fun a => (k a).2)
        fun i => funext fun a => congrArg Prod.snd (congrFun (e i) a)) a) }
-- #endregion

/-! ## The theory of any list of operations and laws -/

section
variable (P : Presentation)

-- #region equal-in-all
/-- Two expressions count as equal if they have the same value in every model of `P`. -/
def EqualInAll (n : Nat) (s t : P.sig.Term (Fin n)) : Prop :=
  ∀ (A : Type) (ops : P.sig.Ops A), P.IsModel ops → ∀ v : Pow A n, s.eval ops v = t.eval ops v

/-- An operation of the theory: an expression, where equal ones are glued. -/
def Oper (n : Nat) : Type := Quot (EqualInAll P n)
-- #endregion

variable {P}

/-- The value of a glued expression in a model. -/
def Oper.eval {n : Nat} (q : Oper P n) {A : Type} (ops : P.sig.Ops A) (h : P.IsModel ops)
    (v : Pow A n) : A := Quot.lift (fun t => t.eval ops v) (fun _ _ e => e A ops h v) q

theorem Oper.ext {n : Nat} {q r : Oper P n} (e : ∀ (A : Type) (ops : P.sig.Ops A) (h : P.IsModel ops)
    (v : Pow A n), q.eval ops h v = r.eval ops h v) : q = r := by
  induction q using Quot.ind
  induction r using Quot.ind
  exact Quot.sound e

def substSig {S : Signature} {X Y : Type} (σ : X → S.Term Y) : S.Term X → S.Term Y
  | .var x => σ x
  | .op o inputs => .op o fun i => substSig σ (inputs i)

theorem eval_substSig {S : Signature} {X Y A : Type} (ops : S.Ops A) (env : Y → A)
    (σ : X → S.Term Y) (t : S.Term X) :
    (substSig σ t).eval ops env = t.eval ops (fun x => (σ x).eval ops env) := by
  induction t with
  | var x => rfl
  | op o inputs ih => exact congrArg (ops o) (funext ih)

/-- Choose an expression from each class. -/
noncomputable def Oper.rep {n : Nat} (q : Oper P n) : P.sig.Term (Fin n) :=
  Classical.choose (Quot.exists_rep q)

theorem Oper.eval_rep {n : Nat} (q : Oper P n) {A : Type} (ops : P.sig.Ops A) (h : P.IsModel ops)
    (v : Pow A n) : q.rep.eval ops v = q.eval ops h v := by
  have e := Classical.choose_spec (Quot.exists_rep q)
  exact congrArg (fun r : Oper P n => r.eval ops h v) e

noncomputable def Oper.plug {m n : Nat} (q : Oper P m) (g : Fin m → Oper P n) : Oper P n :=
  Quot.mk _ (substSig (fun i => (g i).rep) q.rep)

theorem Oper.eval_plug {m n : Nat} (q : Oper P m) (g : Fin m → Oper P n) {A : Type}
    (ops : P.sig.Ops A) (h : P.IsModel ops) (v : Pow A n) :
    (q.plug g).eval ops h v = q.eval ops h (fun i => (g i).eval ops h v) := by
  show (substSig _ q.rep).eval ops v = _
  rw [eval_substSig, q.eval_rep ops h]
  exact congrArg _ (funext fun i => (g i).eval_rep ops h v)

-- #region theory-of
/-- Every list of operations and laws has a theory. Its arrows `m → n` are `n` glued expressions. -/
noncomputable def theoryOf (P : Presentation) : LawvereTheory where
  Arr m n    := Fin n → Oper P m
  one _      := fun i => Quot.mk _ (.var i)
  after g f  := fun i => (g i).plug f
  one_after _ := funext fun _ => Oper.ext fun _ ops h v => Oper.eval_plug _ _ ops h v
  after_one _ := funext fun _ => Oper.ext fun _ ops h v => Oper.eval_plug _ _ ops h v
  assoc _ g f := funext fun _ => Oper.ext fun _ ops h v => by
    rw [Oper.eval_plug, Oper.eval_plug, Oper.eval_plug]
    exact congrArg _ (funext fun j => (Oper.eval_plug (g j) f ops h v).symm)
  wire f     := fun i => Quot.mk _ (.var (f i))
  wire_id _  := rfl
  wire_after g f := funext fun i => Oper.ext fun _ ops h v =>
    (Oper.eval_plug (Quot.mk _ (.var (g i))) (fun j => Quot.mk _ (.var (f j))) ops h v).symm
  tuple f    := fun i => f i 0
  proj_tuple _ _ := funext fun | 0 => Oper.ext fun _ ops h v => Oper.eval_plug _ _ ops h v
  unique _ _ e := funext fun i => Oper.ext fun _ ops h v =>
    (Oper.eval_plug _ _ ops h v).symm.trans
      ((congrArg (fun q => Oper.eval q ops h v) (congrFun (e i) 0)).trans (Oper.eval_plug _ _ ops h v))
-- #endregion

-- #region agree
/-- Read an expression in the monoid of lists: its word. -/
def toWord {n : Nat} (t : monSig.Term (Fin n)) : Word n :=
  t.eval (monOps (lists (Fin n))) (fun i => [i])

/-- The value of an expression in a monoid depends on its word only. -/
theorem eval_by_word (M : Mon) {n : Nat} (t : monSig.Term (Fin n)) (v : Pow M.Carrier n) :
    t.eval (monOps M) v = fold M v (toWord t) := by
  induction t with
  | var i => exact (M.mul_one (v i)).symm
  | op o inputs ih =>
    cases o with
    | unit => rfl
    | mul => exact (congr (congrArg M.mul (ih 0)) (ih 1)).trans (fold_append M v _ _).symm

/-- So the arrows `n → 1` of the theory of the *list* `monoids` are the words in `n` letters. -/
theorem same_iff_word {n : Nat} (s t : monSig.Term (Fin n)) :
    (∀ M : Mon, ∀ v, s.eval (monOps M) v = t.eval (monOps M) v) ↔ toWord s = toWord t :=
  ⟨fun h => h (lists (Fin n)) fun i => [i],
   fun h M v => by rw [eval_by_word, eval_by_word, h]⟩
-- #endregion
end

end Cats.III.L5_2
