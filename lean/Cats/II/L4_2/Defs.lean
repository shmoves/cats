/-
Lecture II 4.2: The Yoneda Lemma. Definitions used by the exercises.
-/
import Cats.Hom
import Cats.NatTrans
namespace Cats.II.L4_2
open Cats

universe u

variable {C : Type u} [Category.{u, 0} C]

/-! ## The lemma -/

-- #region phi
/-- From a transformation to an element: look at the component at `a`, and there at the identity. -/
def phi {a : C} {F : Functor C Type} (α : NatTrans (homFrom a) F) : F.obj a :=
  α.app a (𝟙 a)
-- #endregion

-- #region psi
/-- From an element to a transformation: send the arrow `h` to `F h` applied to `q`. -/
def psi {a : C} {F : Functor C Type} (q : F.obj a) : NatTrans (homFrom a) F where
  app x := fun h : a ⟶ x => F.map h q
  naturality {x y} g := by
    funext (h : a ⟶ x)
    calc F.map g (F.map h q)
      _ = F.map (g ⊚ h) q := (congrFun (F.map_comp g h) q).symm   -- `F` respects composition
-- #endregion

-- #region phi-psi
/-- Element, transformation, element: back where we started. -/
theorem phi_psi {a : C} {F : Functor C Type} (q : F.obj a) : phi (psi q) = q :=
  calc F.map (𝟙 a) q
    _ = q := congrFun (F.map_id a) q                              -- `F` respects identities
-- #endregion

-- #region psi-phi
/-- Transformation, element, transformation: back where we started. -/
theorem psi_phi {a : C} {F : Functor C Type} (α : NatTrans (homFrom a) F) : psi (phi α) = α := by
  apply NatTrans.ext
  intro x
  funext (h : a ⟶ x)
  calc F.map h (α.app a (𝟙 a))
    _ = α.app x (h ⊚ 𝟙 a) := congrFun (α.naturality h) (𝟙 a)      -- the square of `h`, at the identity
    _ = α.app x h         := congrArg (α.app x) (Category.comp_id h)
-- #endregion

-- #region agree
/-- Two transformations out of a hom-functor are equal as soon as they agree at one element. -/
theorem eq_of_agree {a : C} {F : Functor C Type} {α β : NatTrans (homFrom a) F}
    (h : α.app a (𝟙 a) = β.app a (𝟙 a)) : α = β :=
  calc α
    _ = psi (phi α) := (psi_phi α).symm
    _ = psi (phi β) := congrArg psi h
    _ = β           := psi_phi β
-- #endregion

/-! ## Size -/

-- #region size
/-- All natural transformations out of `A → _`, collected in one type. It is a large one ... -/
example (A : Type) (F : Functor Type Type) : Type 1 := NatTrans (homFrom A) F
/-- ... but the elements that they correspond to form a small one. -/
example (A : Type) (F : Functor Type Type) : Type := F.obj A
-- #endregion

/-! ## Without naturality -/

section Odd
open Classical

-- #region odd
/-- Picks `true`, except when it is asked for a number: then it picks `false`. -/
noncomputable def oddBox (x : Type) (k : Bool → x) : x :=
  if x = Nat then k false else k true
-- #endregion

theorem bool_ne_nat : Bool ≠ Nat := by
  intro h
  have three : ∀ a b c : Bool, a = b ∨ a = c ∨ b = c := by decide
  rw [h] at three
  have := three 0 1 2
  simp at this

-- #region odd-not-natural
/-- At the identity it shows `true`. The transformation made from `true` answers 1 to `Bool.toNat`. -/
theorem oddBox_at_id : oddBox Bool (fun b => b) = true := by
  simp [oddBox, bool_ne_nat]

/-- But the odd box answers 0. The value at the identity did not determine it. -/
theorem oddBox_at_toNat : oddBox Nat Bool.toNat = 0 := by
  simp [oddBox]
-- #endregion
end Odd

/-! ## Programs -/

-- #region functors
def listF : Functor Type Type where
  obj := List
  map := List.map
  map_id _ := by funext xs; exact List.map_id xs
  map_comp g f := by funext xs; exact (List.map_map (g := g) (f := f) (l := xs)).symm

def optionF : Functor Type Type where
  obj := Option
  map := Option.map
  map_id _ := by funext m; cases m <;> rfl
  map_comp _ _ := by funext m; cases m <;> rfl
-- #endregion

-- #region box
/-- Hide a list in a polymorphic function. -/
def hide {A : Type} (xs : List A) : (x : Type) → (A → x) → List x :=
  fun _ k => xs.map k

/-- Get it out again: ask with the function that changes nothing. -/
def reveal {A : Type} (box : (x : Type) → (A → x) → List x) : List A :=
  box A (fun a => a)

example : hide [3, 1, 4] String (fun n => toString n) = ["3", "1", "4"] := by decide
example : reveal (hide [3, 1, 4]) = [3, 1, 4] := by decide
-- #endregion

-- #region box-is-yoneda
/-- These are `psi` and `phi` for the functor `List`. -/
example {A : Type} (xs : List A) (x : Type) (k : A → x) :
    (psi (F := listF) (a := A) xs).app x k = hide xs x k := rfl
example {A : Type} (α : NatTrans (homFrom A) listF) :
    phi α = reveal (fun x => α.app x) := rfl
-- #endregion

-- #region reader
/-- For `F x = (R → x)` the hidden value is a function `R → A`, and it is used by composing. -/
example {A R : Type} (g : R → A) (x : Type) (k : A → x) :
    (psi (F := homFrom R) (a := A) g).app x k = k ∘ g := rfl
-- #endregion

/-! ## Continuation passing -/

-- #region cps
/-- `F` is the identity functor: a value of `A` becomes "tell me what to do with it". -/
def suspend {A : Type} (a : A) : (r : Type) → (A → r) → r :=
  fun _ k => k a

def run {A : Type} (c : (r : Type) → (A → r) → r) : A :=
  c A (fun a => a)

example {A : Type} (a : A) : run (suspend a) = a := rfl
-- #endregion

-- #region cps-code
/-- Direct style: every call returns its result. -/
def square (n : Nat) : Nat := n * n
def sumOfSquares (m n : Nat) : Nat := square m + square n

/-- Continuation passing style: every call hands its result to `k`. -/
def squareK {r : Type} (n : Nat) (k : Nat → r) : r := k (n * n)
def sumOfSquaresK {r : Type} (m n : Nat) (k : Nat → r) : r :=
  squareK m fun a =>        -- first square m, call the result a
  squareK n fun b =>        -- then square n, call the result b
  k (a + b)                 -- then hand over the sum

example : sumOfSquaresK 3 4 (fun s => s) = 25 := rfl
example : sumOfSquaresK 3 4 (fun s => s % 2 == 0) = false := rfl
-- #endregion

/-! ## Arrows into an object -/

-- #region op
/-- In the opposite category, the arrows out of `b` are the arrows of `C` into `b`. -/
theorem homFrom_op (b : C) : homFrom (C := Op C) ⟨b⟩ = homTo b := rfl
-- #endregion

-- #region phi-to
/-- The contravariant version needs no new proof. It is the same lemma, used in `Op C`. -/
def phiTo {b : C} {F : Functor (Op C) Type} (α : NatTrans (homTo b) F) : F.obj ⟨b⟩ :=
  phi (C := Op C) (a := ⟨b⟩) α

def psiTo {b : C} {F : Functor (Op C) Type} (q : F.obj ⟨b⟩) : NatTrans (homTo b) F :=
  psi (C := Op C) (a := ⟨b⟩) q

theorem phiTo_psiTo {b : C} {F : Functor (Op C) Type} (q : F.obj ⟨b⟩) : phiTo (psiTo q) = q :=
  phi_psi (C := Op C) (a := ⟨b⟩) q
theorem psiTo_phiTo {b : C} {F : Functor (Op C) Type} (α : NatTrans (homTo b) F) :
    psiTo (phiTo α) = α :=
  psi_phi (C := Op C) (a := ⟨b⟩) α
-- #endregion

/-! ## The version with "there is" -/

-- #region pending
/-- An element of `F` at some hidden object, together with an arrow that is still to be applied. -/
structure Pending (F : Functor C Type) (a : C) where
  {src : C}
  arrow : src ⟶ a
  value : F.obj src

/-- Do what is pending. -/
def Pending.finish {F : Functor C Type} {a : C} (p : Pending F a) : F.obj a :=
  F.map p.arrow p.value
-- #endregion

-- #region slide
/-- Part of the pending work may be done now: `f ⊚ h` at `v` counts as the same as `f` at `F h v`. -/
inductive Slide {F : Functor C Type} {a : C} : Pending F a → Pending F a → Prop
  | slide {x y : C} (h : x ⟶ y) (f : y ⟶ a) (v : F.obj x) : Slide ⟨f ⊚ h, v⟩ ⟨f, F.map h v⟩

/-- Pending values, where pairs that are connected by slides count as equal. -/
def CoYoneda (F : Functor C Type) (a : C) := Quot (Slide (F := F) (a := a))
-- #endregion

-- #region coyoneda
/-- `finish` respects the slides, because `F` respects composition. -/
def lower {F : Functor C Type} {a : C} : CoYoneda F a → F.obj a :=
  Quot.lift Pending.finish (by
    intro _ _ s
    cases s with
    | slide h f v => exact congrFun (F.map_comp f h) v)

/-- Nothing is pending. -/
def lift {F : Functor C Type} {a : C} (q : F.obj a) : CoYoneda F a :=
  Quot.mk _ ⟨𝟙 a, q⟩

theorem lower_lift {F : Functor C Type} {a : C} (q : F.obj a) : lower (lift q) = q :=
  congrFun (F.map_id a) q

theorem lift_lower {F : Functor C Type} {a : C} (p : CoYoneda F a) : lift (lower p) = p := by
  induction p using Quot.ind with
  | mk p =>
    obtain ⟨f, v⟩ := p
    -- one slide connects `(id ∘ f, v)` with `(id, F f v)`
    have s := Quot.sound (Slide.slide f (𝟙 a) v)
    rw [Category.id_comp] at s
    exact s.symm
-- #endregion

/-! ## For the exercises -/

-- #region poly
/-- A box with an `x` for each of the two handlers. -/
abbrev TwoHandlers (A : Type) := (r : Type) → r → (A → r) → r
-- #endregion

-- #region later
/-- A box of `F`, asked as `Yoneda` asks: nothing is mapped until `k` arrives. -/
def Later (F : Type → Type) (A : Type) := (x : Type) → (A → x) → F x

/-- Mapping over it only composes functions. `F` is not touched. -/
def Later.map {F : Type → Type} {A B : Type} (g : A → B) (b : Later F A) : Later F B :=
  fun x k => b x (fun a => k (g a))
-- #endregion

-- #region cmd
/-- The orders that a small robot understands. The index says what kind of answer comes back. -/
inductive Order : Type → Type 1 where
  | askName : Order String
  | askAge  : Order Nat
  | move (steps : Nat) : Order Unit

/-- An order, and what will be done with its answer. -/
structure Planned (F : Type → Type 1) (A : Type) where
  {src : Type}
  todo  : src → A
  order : F src

/-- `Order` has no `map`. The pair always has one. -/
def Planned.map {F : Type → Type 1} {A B : Type} (g : A → B) (p : Planned F A) : Planned F B :=
  ⟨fun s => g (p.todo s), p.order⟩
-- #endregion

end Cats.II.L4_2
