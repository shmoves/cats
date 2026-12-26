/-
Lecture III 7.2: Coends. Definitions used by the chapter and the exercises.
The shared file `Cats/End.lean` has `Prof` and `End`.
-/
import Cats.End
import Cats.II.L3_1.Defs
import Cats.II.L4_2.Defs
import Cats.III.L5_2.Defs
import Cats.III.L6_2.Defs
import Cats.III.L7_1.Defs
namespace Cats.III.L7_2
open Cats

universe u w

variable {C : Type u} [Category.{u, 0} C]

/-! ## Cowedge and coend -/

-- #region cowedge
/-- A cowedge under `P`: one function from every diagonal entry into the same type `S`.
For `f : a ⟶ b`, both ways from `P b a` down to `S` agree. -/
structure Cowedge (P : Prof C) (S : Type w) where
  leg     : (a : C) → P.at a a → S
  cowedge : ∀ {a b : C} (f : a ⟶ b) (r : P.at b a), leg a (P.lmap f r) = leg b (P.rmap f r)
-- #endregion

-- #region coend
/-- The sum of all diagonal entries: an object, and an entry at this object. -/
abbrev Sum (P : Prof C) : Type u := (a : C) × P.at a a

/-- One gluing for every `f : a ⟶ b` and every `r` in `P b a`. -/
inductive Glue (P : Prof C) : Sum P → Sum P → Prop where
  | along {a b : C} (f : a ⟶ b) (r : P.at b a) : Glue P ⟨a, P.lmap f r⟩ ⟨b, P.rmap f r⟩

/-- The coend: first add, then glue. -/
def Coend (P : Prof C) : Type u := Quot (Glue P)

/-- The injection at `a`. -/
def inj {P : Prof C} (a : C) (r : P.at a a) : Coend P := Quot.mk _ ⟨a, r⟩

/-- The injections are a cowedge. -/
def Coend.cowedge (P : Prof C) : Cowedge P (Coend P) := ⟨inj, fun f r => Quot.sound (.along f r)⟩
-- #endregion

-- #region ind
/-- Every element of the coend is `inj a r` for some `a` and `r`. To prove something for all
elements, it is enough to prove it for these. -/
theorem Coend.ind {P : Prof C} {M : Coend P → Prop} (h : ∀ a r, M (inj a r)) (q : Coend P) : M q :=
  Quot.ind (β := M) (fun p => h p.1 p.2) q
-- #endregion

-- #region universal
/-- Every cowedge gives a function out of the coend ... -/
def Coend.elim {P : Prof C} {S : Type w} (W : Cowedge P S) : Coend P → S :=
  Quot.lift (fun p => W.leg p.1 p.2) (by intro _ _ g; cases g with | along f r => exact W.cowedge f r)

/-- ... that agrees with it on every entry, and it is the only one. -/
theorem Coend.universal {P : Prof C} {S : Type w} (W : Cowedge P S) :
    ∃ h : Coend P → S, (∀ a r, h (inj a r) = W.leg a r) ∧
      ∀ k : Coend P → S, (∀ a r, k (inj a r) = W.leg a r) → k = h :=
  ⟨Coend.elim W, fun _ _ => rfl,
   fun _ hk => funext (Coend.ind hk)⟩
-- #endregion

-- #region dinat
/-- A cowedge is a dinatural transformation into a constant. There is nothing to prove. -/
def cowedgeToDinat {P : Prof C} {S : Type} (W : Cowedge P S) :
    III.L6_2.DinatTrans P (III.L6_2.constProf C S) where
  app := W.leg
  dinatural f r := W.cowedge f r

def dinatToCowedge {P : Prof C} {S : Type} (α : III.L6_2.DinatTrans P (III.L6_2.constProf C S)) :
    Cowedge P S where
  leg := α.app
  cowedge f r := α.dinatural f r

example (P : Prof C) (S : Type) (W : Cowedge P S) : dinatToCowedge (cowedgeToDinat W) = W := rfl
-- #endregion

/-! ## Round trips again -/

section
open Cats.I.L2_1 (Two up)
open Cats.III.L6_1 (Ferry Journey)
open Cats.III.L6_2 (trips ashRed ashBlue birchRed birchBlue)

-- #region circuits
/-- The two red round trips are glued: both come from the bare red ferry, from Birch to Ash. -/
def bareRed : trips.at .hi .lo := ⟨.red, 𝟙 _, 𝟙 _⟩

example : trips.lmap (b := .lo) up bareRed = ashRed := rfl      -- the road in front
example : trips.rmap (a := .hi) up bareRed = birchRed := rfl    -- the road behind

theorem red_is_one : inj (P := trips) .lo ashRed = inj .hi birchRed :=
  (Coend.cowedge trips).cowedge up bareRed

/-- "Which ferry?" is a cowedge, so it is a function on the coend. -/
def whichFerry : Coend trips → Ferry := Coend.elim ⟨fun _ j => j.ferry, fun _ _ => rfl⟩

/-- So red and blue have not been glued. -/
theorem red_not_blue : inj (P := trips) .lo ashRed ≠ inj .lo ashBlue :=
  fun h => nomatch congrArg whichFerry h
-- #endregion

-- #region not-a-cowedge
/-- "Where does it start?" is a function on the sum. It is not a cowedge. -/
example : ¬ ∃ h : Coend trips → Two, ∀ a r, h (inj a r) = a := by
  rintro ⟨h, start⟩
  have e : Two.lo = Two.hi := (start .lo ashRed).symm.trans ((congrArg h red_is_one).trans (start .hi birchRed))
  exact nomatch e
-- #endregion
end

/-! ## Coend and coequaliser -/

section
variable {J : Type} [Category.{0, 0} J]

-- #region coequaliser
/-- One entry of `P b a` for every arrow `f : a ⟶ b`. -/
abbrev Off (P : Prof J) : Type := (a : J) × (b : J) × (_ : a ⟶ b) × P.at b a

def toSource (P : Prof J) : Off P → Sum P := fun ⟨a, _, f, r⟩ => ⟨a, P.lmap f r⟩
def toTarget (P : Prof J) : Off P → Sum P := fun ⟨_, b, f, r⟩ => ⟨b, P.rmap f r⟩

/-- The coend is the coequaliser of these two functions, in the sense of II 3.1. -/
theorem coend_isCoequaliser (P : Prof J) :
    II.L3_1.IsCoequaliser (Obj := Type) (toSource P) (toTarget P) (fun p => inj p.1 p.2) where
  agree := funext fun ⟨_, _, f, r⟩ => Quot.sound (.along f r)
  factor h e := ⟨Coend.elim ⟨fun a r => h ⟨a, r⟩, fun f r => congrFun e ⟨_, _, f, r⟩⟩, rfl⟩
  unique _ _ e := funext (Coend.ind fun a r => congrFun e ⟨a, r⟩)
-- #endregion
end

/-! ## Hidden types -/

-- #region hidden
/-- A value of a type that is not named outside, and one thing to do with it. -/
structure Hidden : Type 1 where
  X     : Type
  state : X
  read  : X → Nat

def three : Hidden := ⟨List Char, ['a', 'b', 'c'], List.length⟩
def seven : Hidden := ⟨Nat, 7, fun n => n⟩

/-- The user cannot look at `state`, but can apply `read` to it. -/
def Hidden.ask (h : Hidden) : Nat := h.read h.state

example : [three, seven].map Hidden.ask = [3, 7] := rfl
-- #endregion

-- #region handler
/-- To use a hidden type, bring a function that is ready for every type. -/
def Hidden.use {S : Type} (h : Hidden) (handler : (X : Type) → X → (X → Nat) → S) : S :=
  handler h.X h.state h.read

example : three.use (fun _ x f => f x + 1) = 4 := rfl
-- #endregion

-- #region ad-hoc
open Classical in
/-- A handler that asks which type it is. No ordinary program can do that. -/
noncomputable def nosy (X : Type) (_ : X) (_ : X → Nat) : Nat := if X = Bool then 0 else 1
-- #endregion

-- #region machine
/-- A counter. The state type `x` occurs four times: twice it is used up, twice it is produced. -/
def machine : Prof Type where
  obj x := x.2 × (x.1.unop → x.2) × (x.1.unop → Nat)          -- start, step, read
  map φ := fun ⟨start, step, read⟩ =>
    (φ.2 start, fun s => φ.2 (step (φ.1 s)), fun s => read (φ.1 s))
  map_id _ := rfl
  map_comp _ _ := rfl

def onNat   : machine.at Nat Nat := (0, fun n => n + 1, fun n => n)
def onList  : machine.at (List Unit) (List Unit) := ([], fun l => () :: l, List.length)
def byTwos  : machine.at Nat Nat := (0, fun n => n + 2, fun n => n / 2)
-- #endregion

-- #region machines-equal
/-- What the two have in common: start with `[]`, turn a number into a longer list, read a number. -/
def common : machine.at Nat (List Unit) := ([], fun n => List.replicate (n + 1) (), fun n => n)

/-- Number and list are the same element of the coend: they are glued along `length`. -/
theorem nat_is_list : inj (P := machine) Nat onNat = inj (List Unit) onList := by
  have glue : inj (P := machine) (List Unit) (machine.lmap List.length common)
      = inj Nat (machine.rmap List.length common) := (Coend.cowedge machine).cowedge _ common
  have left : machine.lmap (b := List Unit) List.length common = onList := by
    refine Prod.ext rfl (Prod.ext (funext fun l => ?_) rfl)
    show List.replicate (l.length + 1) () = () :: l
    exact (List.eq_replicate_iff.mpr ⟨rfl, fun _ _ => rfl⟩ : () :: l = List.replicate (l.length + 1) ()).symm
  have right : machine.rmap (a := Nat) List.length common = onNat := by
    refine Prod.ext rfl (Prod.ext (funext fun n => ?_) rfl)
    exact List.length_replicate
  rw [left, right] at glue
  exact glue.symm
-- #endregion

-- #region answers
/-- What a user can find out: press n times, then read. -/
def press {X : Type} (m : machine.at X X) : Nat → X
  | 0 => m.1
  | n + 1 => m.2.1 (press m n)

/-- It is a cowedge: glued machines give the same answers. -/
def answers : Cowedge machine (Nat → Nat) where
  leg _ m := fun n => m.2.2 (press m n)
  cowedge {a b} f r := by
    funext n
    obtain ⟨s, m, rd⟩ := r
    have go : ∀ n, f (press (machine.lmap f (s, m, rd)) n) = press (machine.rmap f (s, m, rd)) n := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => exact congrArg (fun y => f (m y)) ih
    exact congrArg rd (go n)

theorem twos_same_answers : answers.leg Nat byTwos = answers.leg Nat onNat := by
  have p : ∀ n, press byTwos n = 2 * n := by
    intro n; induction n with
    | zero => rfl
    | succ n ih => show press byTwos n + 2 = _; omega
  have q : ∀ n, press onNat n = n := by
    intro n; induction n with
    | zero => rfl
    | succ n ih => exact congrArg (· + 1) ih
  funext n
  show press byTwos n / 2 = press onNat n
  rw [p, q]; omega
-- #endregion

-- #region pieces
/-- Two states are linked if steps, forwards or backwards, lead from one to the other. -/
inductive Linked {X : Type} (step : X → X) : X → X → Prop where
  | step (x : X) : Linked step x (step x)
  | refl (x : X) : Linked step x x
  | symm {x y : X} : Linked step x y → Linked step y x
  | trans {x y z : X} : Linked step x y → Linked step y z → Linked step x z

/-- "All states are linked", reachable or not. This is a cowedge too. -/
def onePiece : Cowedge machine Prop where
  leg _ m := ∀ x y, Linked m.2.1 x y
  cowedge {a b} f r := by
    obtain ⟨s, m, rd⟩ := r
    have there : ∀ {x y : a}, Linked (fun u => m (f u)) x y → Linked (fun v => f (m v)) (f x) (f y) := by
      intro x y h
      induction h with
      | step x => exact .step (f x)
      | refl x => exact .refl _
      | symm _ ih => exact .symm ih
      | trans _ _ ih ih' => exact .trans ih ih'
    have back : ∀ {x y : b}, Linked (fun v => f (m v)) x y → Linked (fun u => m (f u)) (m x) (m y) := by
      intro x y h
      induction h with
      | step x => exact .step (m x)
      | refl x => exact .refl _
      | symm _ ih => exact .symm ih
      | trans _ _ ih ih' => exact .trans ih ih'
    exact propext
      ⟨fun h x y => .trans (.step x) (.trans (there (h (m x) (m y))) (.symm (.step y))),
       fun h x y => .trans (.step x) (.trans (back (h (f x) (f y))) (.symm (.step y)))⟩

/-- The counter by twos has a second piece, the odd numbers. So it has not been glued. -/
theorem twos_not_glued : inj (P := machine) Nat byTwos ≠ inj Nat onNat := by
  intro e
  have same : (∀ x y, Linked byTwos.2.1 x y) = (∀ x y, Linked onNat.2.1 x y) :=
    congrArg (Coend.elim onePiece) e
  have fromZero : ∀ n : Nat, Linked onNat.2.1 0 n := by
    intro n; induction n with
    | zero => exact .refl _
    | succ n ih => exact .trans ih (.step n)
  have parity : ∀ {x y : Nat}, Linked byTwos.2.1 x y → x % 2 = y % 2 := by
    intro x y h
    induction h with
    | step x => show x % 2 = (x + 2) % 2; omega
    | refl x => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih ih' => exact ih.trans ih'
  have all := same.mpr fun x y => .trans (.symm (fromZero x)) (fromZero y)
  exact absurd (parity (all 0 1)) (by decide)
-- #endregion

-- #region half
/-- "Half of n" takes the start to the start, a step to a step, and keeps what is read. -/
example : (byTwos.1 : Nat) / 2 = onNat.1 := rfl
example (n : Nat) : byTwos.2.1 n / 2 = onNat.2.1 (n / 2) := by
  show (n + 2) / 2 = n / 2 + 1; omega
example (n : Nat) : byTwos.2.2 n = onNat.2.2 (n / 2) := rfl

/-- But no half step leads back. -/
example : ¬ ∃ m : Nat → Nat, ∀ n, m (n / 2) = byTwos.2.1 n := by
  rintro ⟨m, h⟩
  exact absurd ((h 0).symm.trans (h 1)) (by decide)
-- #endregion

/-! ## Functions out of a coend -/

-- #region into-set
/-- Functions from `P` into a fixed type `S`. The two places have changed sides. -/
def intoSet (P : Prof C) (S : Type) : Prof C where
  obj x := P.at x.2 x.1.unop → S
  map {x y} φ := fun t r => t (P.dimap (b := y.1.unop) (b' := x.1.unop) φ.2 φ.1 r)
  map_id x := by
    funext t r
    exact congrArg t (III.L6_2.dimap_id P r)
  map_comp {x y z} ψ φ := by
    funext t r
    exact congrArg t (III.L6_2.dimap_comp P ψ.2 φ.2 ψ.1 φ.1 r).symm

/-- It is the profunctor of 6.2 whose end is the dinatural transformations, for a constant target. -/
example (P : Prof C) (S : Type) : intoSet P S = III.L6_2.between P (III.L6_2.constProf C S) := rfl
-- #endregion

-- #region continuity
/-- A function out of the coend is a family of functions that fit ... -/
def cases {P : Prof C} {S : Type} (h : Coend P → S) : End (intoSet P S) :=
  ⟨fun a r => h (inj a r), fun f => funext fun r => congrArg h ((Coend.cowedge P).cowedge f r)⟩

/-- ... and every such family is one function out of the coend. -/
def ofCases {P : Prof C} {S : Type} (x : End (intoSet P S)) : Coend P → S :=
  Coend.elim ⟨x.1, fun f r => congrFun (x.2 f) r⟩

theorem cases_ofCases {P : Prof C} {S : Type} (x : End (intoSet P S)) : cases (ofCases x) = x := rfl
theorem ofCases_cases {P : Prof C} {S : Type} (h : Coend P → S) : ofCases (cases h) = h :=
  funext (Coend.ind fun _ _ => rfl)
-- #endregion

/-! ## Co-Yoneda by calculation -/

-- #region pend
/-- The integrand: at (x, y), pairs of an arrow `x ⟶ a` and an element of `F y`. -/
def pend (a : C) (F : Functor C Type) : Prof C where
  obj x := (x.1.unop ⟶ a) × F.obj x.2
  map {x y} φ := fun r => (Category.comp (Obj := C) (r.1 : x.1.unop ⟶ a) φ.1, F.map φ.2 r.2)
  map_id x := by
    funext r
    exact Prod.ext (Category.comp_id (Obj := C) r.1) (congrFun (F.map_id x.2) r.2)
  map_comp {x y z} ψ φ := by
    funext r
    exact Prod.ext (Category.assoc (Obj := C) r.1 φ.1 ψ.1).symm (congrFun (F.map_comp ψ.2 φ.2) r.2)
-- #endregion

-- #region same-as-before
open Cats.II.L4_2 (CoYoneda Slide) in
/-- Its coend is the type `CoYoneda F a` of II 4.2: the gluings are the slides. -/
def toPending {a : C} {F : Functor C Type} : Coend (pend a F) → CoYoneda F a :=
  Coend.elim ⟨fun _ r => Quot.mk _ ⟨r.1, r.2⟩, fun {x y} f r => by
    have s := Quot.sound (Slide.slide (F := F) (a := a) f r.1 r.2)
    -- each lift also puts an identity on the other side; these two equations remove it
    have e₁ : F.map (𝟙 x) r.2 = r.2 := congrFun (F.map_id x) r.2
    have e₂ : Category.comp (Obj := C) (r.1 : y ⟶ a) (𝟙 y) = r.1 := Category.comp_id _
    show (Quot.mk Slide ⟨(r.1 : y ⟶ a) ⊚ f, F.map (𝟙 x) r.2⟩ : CoYoneda F a)
       = Quot.mk Slide ⟨(r.1 : y ⟶ a) ⊚ 𝟙 y, F.map f r.2⟩
    rw [e₁, e₂]; exact s⟩
-- #endregion

-- #region lines
/-- The test functor `x ↦ (F x → s)`. It turns arrows round, so it is a functor on `Op C`. -/
def testOn (F : Functor C Type) (s : Type) : Functor (Op C) Type where
  obj x := F.obj x.unop → s
  map {x y} f := fun t v => t (F.map (A := y.unop) (B := x.unop) f v)
  map_id x := by funext t v; exact congrArg t (congrFun (F.map_id x.unop) v)
  map_comp g f := by funext t v; exact congrArg t (congrFun (F.map_comp f g) v)

/-- Line 2 to line 3: currying, one entry at a time. -/
def curried (a : C) (F : Functor C Type) (s : Type) :
    NatTrans (intoSet (pend a F) s) (III.L7_1.weighTo a (testOn F s)) where
  app _ := fun t k v => t (k, v)
  naturality _ := rfl

def uncurried (a : C) (F : Functor C Type) (s : Type) :
    NatTrans (III.L7_1.weighTo a (testOn F s)) (intoSet (pend a F) s) where
  app _ := fun t r => t r.1 r.2
  naturality _ := rfl
-- #endregion

-- #region calculate
open Cats.III.L7_1 (mapEnd evalTo spreadTo)

/-- The four lines of the calculation, read downwards ... -/
def down (a : C) (F : Functor C Type) (s : Type) (h : Coend (pend a F) → s) : F.obj a → s :=
  evalTo (F := testOn F s)          -- contravariant Yoneda
    (mapEnd (curried a F s)         -- currying under the integral sign
      (cases h))                    -- continuity

/-- ... and upwards. -/
def upwards (a : C) (F : Functor C Type) (s : Type) (t : F.obj a → s) : Coend (pend a F) → s :=
  ofCases (mapEnd (uncurried a F s) (spreadTo (F := testOn F s) t))

/-- Unfolded, all the machinery has gone. -/
theorem down_is (a : C) (F : Functor C Type) (s : Type) (h : Coend (pend a F) → s) :
    down a F s h = fun q => h (inj a (𝟙 a, q)) := rfl

theorem upwards_is (a : C) (F : Functor C Type) (s : Type) (t : F.obj a → s) (x : C)
    (k : x ⟶ a) (v : F.obj x) : upwards a F s t (inj x (k, v)) = t (F.map k v) := rfl
-- #endregion

-- #region yoneda-to
/-- 7.1 has the two functions, and that `spreadTo` and then `evalTo` changes nothing.
Here is the other round trip. -/
theorem spreadTo_evalTo {b : C} {G : Functor (Op C) Type} (x : End (III.L7_1.weighTo b G)) :
    spreadTo (evalTo x) = x := by
  refine Subtype.ext (funext fun a => funext fun (h : a ⟶ b) => ?_)
  -- the wedge condition for `h`, at the identity of `b`
  have fit : G.map (𝟙 (⟨a⟩ : Op C)) (x.1 a (𝟙 b ⊚ h))
      = G.map (A := ⟨b⟩) (B := ⟨a⟩) h (x.1 b (𝟙 b ⊚ 𝟙 b)) := congrFun (x.2 h) (𝟙 b)
  rw [G.map_id, Category.id_comp, Category.id_comp] at fit
  exact fit.symm
-- #endregion

-- #region down-natural
/-- Line by line the calculation does not look at `s`: composing with `g : s → t` may be done
before or after. This is what the last step needs. -/
theorem down_natural (a : C) (F : Functor C Type) {s t : Type} (g : s → t)
    (h : Coend (pend a F) → s) : down a F t (fun q => g (h q)) = fun v => g (down a F s h v) := rfl
-- #endregion

-- #region from-tests
/-- The last step. If functions out of `X` and out of `Y` correspond for every `s`,
naturally in `s`, then the two identities give functions between `X` and `Y` that are inverse. -/
theorem same_tests {X Y : Type u} (φ : (s : Type u) → (X → s) → (Y → s))
    (ψ : (s : Type u) → (Y → s) → (X → s))
    (φψ : ∀ s t, φ s (ψ s t) = t) (ψφ : ∀ s h, ψ s (φ s h) = h)
    (natural : ∀ {s t : Type u} (g : s → t) (h : X → s), φ t (fun x => g (h x)) = fun y => g (φ s h y)) :
    (∀ y, ψ Y (fun y => y) (φ X (fun x => x) y) = y) ∧
    (∀ x, φ X (fun x => x) (ψ Y (fun y => y) x) = x) := by
  constructor
  · intro y
    have e := natural (ψ Y fun y => y) (fun x : X => x)      -- naturality at `ψ id`
    rw [φψ Y fun y => y] at e
    exact (congrFun e y).symm
  · intro x
    have e := natural (φ X fun x => x) (ψ Y fun y => y)
    rw [φψ Y fun y => y] at e
    -- the function `φ id ∘ ψ id` and the identity have the same image under φ
    have e' := (ψφ X _).symm.trans ((congrArg (ψ X) e).trans (ψφ X fun x => x))
    exact congrFun e' x
-- #endregion

-- #region coyoneda
/-- The co-Yoneda lemma. The two functions are `down` and `upwards` at the identities. -/
def finish {a : C} {F : Functor C Type} : Coend (pend a F) → F.obj a := upwards a F _ (fun v => v)
def start {a : C} {F : Functor C Type} (q : F.obj a) : Coend (pend a F) := inj a (𝟙 a, q)

theorem finish_start {a : C} {F : Functor C Type} (q : F.obj a) : finish (start q) = q :=
  congrFun (F.map_id a) q

theorem start_finish {a : C} {F : Functor C Type} (p : Coend (pend a F)) : start (finish p) = p := by
  refine Coend.ind (M := fun p => start (finish p) = p) (fun x (k, v) => ?_) p
  -- the gluing along `k : x ⟶ a`, at the pair (id, v)
  have g := (Coend.cowedge (pend a F)).cowedge k (𝟙 a, v)
  have e₁ : (pend a F).lmap k (𝟙 a, v) = (k, v) :=
    Prod.ext (Category.id_comp k) (congrFun (F.map_id x) v)
  have e₂ : (pend a F).rmap k (𝟙 a, v) = (𝟙 a, F.map k v) :=
    Prod.ext (Category.comp_id (𝟙 a)) rfl
  rw [e₁, e₂] at g
  exact g.symm
-- #endregion

/-! ## The monad of a theory -/

section
open Cats.III.L5_2
open Cats.III.L5_1 (Pow pair triple)

-- #region theory-prof
/-- The integrand for a theory: an operation with `n` inputs, and `n` values.
A renaming `g` of the places acts on both. -/
def filled (T : LawvereTheory) (X : Type) : Prof FinSk where
  obj x := T.Arr x.2.size 1 × Pow X x.1.unop.size
  map φ := fun r => (T.after r.1 (T.wire φ.2), rewire φ.1 r.2)
  map_id x := by
    funext r
    refine Prod.ext ?_ rfl
    show T.after r.1 (T.wire fun i => i) = r.1
    rw [T.wire_id, T.after_one]
  map_comp ψ φ := by
    funext r
    refine Prod.ext ?_ rfl
    show T.after r.1 (T.wire fun i => ψ.2 (φ.2 i)) = T.after (T.after r.1 (T.wire φ.2)) (T.wire ψ.2)
    rw [T.wire_after, T.assoc]

/-- What the monad of the theory does to a type `X`. -/
def Free (T : LawvereTheory) (X : Type) : Type := Coend (filled T X)
-- #endregion

-- #region rename
/-- Rename the places of the operation, or fetch the values from the renamed places: the same. -/
theorem rename {T : LawvereTheory} {X : Type} {m n : Nat} (g : Fin m → Fin n)
    (t : T.Arr m 1) (v : Pow X n) :
    inj (P := filled T X) ⟨m⟩ (t, rewire g v) = inj ⟨n⟩ (T.after t (T.wire g), v) := by
  have e := (Coend.cowedge (filled T X)).cowedge (a := ⟨m⟩) (b := ⟨n⟩) g (t, v)
  have e₁ : (filled T X).lmap (a := ⟨n⟩) (a' := ⟨m⟩) (b := ⟨m⟩) g (t, v) = (t, rewire g v) :=
    Prod.ext (by show T.after t (T.wire fun i => i) = t; rw [T.wire_id, T.after_one]) rfl
  rw [e₁] at e
  exact e
-- #endregion

-- #region eval-model
/-- In a model with carrier `X`, every filled operation has a value. Glued pairs have the same
value, so evaluating is a function on the coend. -/
def evaluate {T : LawvereTheory} (M : Model T) : Free T M.Carrier → M.Carrier :=
  Coend.elim ⟨fun n r => M.act (n := n.size) r.1 r.2, fun {m n} g r => by
    show M.act (T.after r.1 (T.wire fun i => i)) (rewire g r.2) = M.act (T.after r.1 (T.wire g)) r.2
    rw [T.wire_id, T.after_one, M.act_after]
    refine congrArg _ (funext fun i => ?_)
    have e : T.after (T.proj i) (T.wire g) = T.proj (g i) := (T.wire_after _ _).symm
    rw [e, M.act_proj]; rfl⟩
-- #endregion

-- #region words-lists
/-- For monoids: put the values into the word. -/
def toList {X : Type} : Free monTheory X → List X :=
  Coend.elim ⟨fun _ r => (r.1 0).map r.2, fun {m n} g r => by
    obtain ⟨t, v⟩ := r
    show (plug (t 0) fun i => [i]).map (rewire g v) = (plug (t 0) fun i => [g i]).map v
    rw [plug_letters]
    show (t 0).map (fun i => v (g i)) = ((t 0).flatMap fun i => [g i]).map v
    rw [← List.map_eq_flatMap, List.map_map]; rfl⟩

/-- For a list of length `n`: the word 0 1 … n-1, and the list as the table of values. -/
def ofList {X : Type} (xs : List X) : Free monTheory X :=
  inj ⟨xs.length⟩ (word (List.finRange xs.length), xs.get)

example : toList (inj (P := filled monTheory Char) ⟨2⟩ (word [1, 0, 0], pair 'a' 'b')) = ['b', 'a', 'a'] := rfl
example : toList (inj (P := filled monTheory Char) ⟨3⟩ (word [0, 1, 2], triple 'b' 'a' 'a')) = ['b', 'a', 'a'] := rfl
-- #endregion
end

/-! ## For the exercises -/

section
universe u₁ u₂ u₃
variable {A : Type u₁} [Category.{u₁, 0} A] {E : Type u₃} [Category.{u₃, 0} E]
open Cats.III.L6_1 (ProfBetween)

-- #region through
/-- Two reasons in a row, over the middle `x`. -/
def through (P : ProfBetween A C) (Q : ProfBetween C E) (a : A) (e : E) : Prof C where
  obj x := P.at a x.2 × Q.at x.1.unop e
  map φ := fun r => (P.rmap φ.2 r.1, Q.lmap φ.1 r.2)
  map_id x := by
    funext r; exact Prod.ext (ProfBetween.dimap_id P r.1) (ProfBetween.dimap_id Q r.2)
  map_comp {x y z} ψ φ := by
    funext r
    refine Prod.ext ?_ ?_
    · show P.rmap (ψ.2 ⊚ φ.2) r.1 = P.rmap ψ.2 (P.rmap φ.2 r.1)
      exact ((ProfBetween.dimap_comp P _ _ _ _ r.1).trans (by rw [Category.comp_id]; rfl)).symm
    · show Q.lmap (Category.comp (Obj := C) φ.1 ψ.1) r.2 = Q.lmap ψ.1 (Q.lmap φ.1 r.2)
      exact ((ProfBetween.dimap_comp Q _ _ _ _ r.2).trans (by rw [Category.comp_id]; rfl)).symm
-- #endregion
end

end Cats.III.L7_2
