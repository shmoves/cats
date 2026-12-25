/-
Lecture 6.1: SOLUTIONS. Spoilers! Work in `Exercises.lean` first.
-/
import Cats.I.L6_1.Defs
namespace Cats.I.L6_1.Solutions
open Cats Cats.I.L2_1 Cats.I.L6_1

universe u₁ v₁ u₂ v₂
variable {C : Type u₁} [Category.{u₁, v₁} C] {D : Type u₂} [Category.{u₂, v₂} D]

-- #region map_iso
theorem map_iso (F : Functor C D) {A B : C} (f : A ⟶ B)
    (h : IsIso f) : IsIso (F.map f) := by
  obtain ⟨g, gf, fg⟩ := h
  refine ⟨F.map g, ?_, ?_⟩
  · rw [← F.map_comp, gf, F.map_id]
  · rw [← F.map_comp, fg, F.map_id]
-- #endregion

-- #region map_split_epi
theorem map_split_epi (F : Functor C D) {A B : C} (f : A ⟶ B) (s : B ⟶ A)
    (h : f ⊚ s = 𝟙 B) : F.map f ⊚ F.map s = 𝟙 (F.obj B) := by
  rw [← F.map_comp, h, F.map_id]
-- #endregion

-- #region reflects_iso
theorem reflects_iso (F : Functor C D) (faithful : Faithful F) (full : Full F)
    {A B : C} (f : A ⟶ B) (h : IsIso (F.map f)) : IsIso f := by
  obtain ⟨k, kf, fk⟩ := h
  obtain ⟨g, hg⟩ := full B A k            -- full: k comes from some g
  refine ⟨g, ?_, ?_⟩
  · apply faithful                        -- faithful: enough to check after F
    rw [F.map_comp, hg, kf, F.map_id]
  · apply faithful
    rw [F.map_comp, hg, fk, F.map_id]
-- #endregion

-- #region monotone
def ofMonotone {P Q : Type} [Preorder P] [Preorder Q] (m : P → Q)
    (mono : ∀ a b, Preorder.le a b → Preorder.le (m a) (m b)) :
    Functor (OrderCat P) (OrderCat Q) where
  obj a := ⟨m a.pt⟩
  map f := ⟨mono _ _ f.down⟩
  map_id _ := rfl
  map_comp _ _ := rfl

theorem toMonotone {P Q : Type} [Preorder P] [Preorder Q]
    (F : Functor (OrderCat P) (OrderCat Q)) (a b : P) (h : Preorder.le a b) :
    Preorder.le (F.obj ⟨a⟩).pt (F.obj ⟨b⟩).pt :=
  let arrow : (⟨a⟩ : OrderCat P) ⟶ ⟨b⟩ := ⟨h⟩
  (F.map arrow).down
-- #endregion

-- #region length
instance : Monoid Nat where
  one := 0
  mul a b := a + b
  one_mul := Nat.zero_add
  mul_one := Nat.add_zero
  mul_assoc := Nat.add_assoc

instance {A : Type} : Monoid (List A) where
  one := []
  mul xs ys := xs ++ ys
  one_mul _ := rfl
  mul_one := List.append_nil
  mul_assoc := List.append_assoc

def lengthFunctor (A : Type) : Functor (MonoidCat (List A)) (MonoidCat Nat) where
  obj _ := .star
  map xs := List.length xs
  map_id _ := rfl
  map_comp _ _ := List.length_append
-- #endregion

-- #region from_discrete
def fromDiscrete {A : Type} (p : A → D) : Functor (Discrete A) D where
  obj a := p a.pt
  map {a b} e := by
    obtain ⟨h⟩ := e      -- h : a = b
    subst h              -- replace b by a everywhere
    exact 𝟙 (p a.pt)
  map_id _ := rfl
  map_comp := by
    intro a b c g f
    obtain ⟨h₁⟩ := f
    obtain ⟨h₂⟩ := g
    subst h₁; subst h₂
    exact (Category.id_comp _).symm
-- #endregion

-- #region erase
theorem erase_comp {A B X : Type} (g : B → X) (f : A → B) :
    eraseMap (g ∘ f) = eraseMap g ∘ eraseMap f := by
  funext v
  cases v <;> rfl

theorem erase_not_id : eraseMap (fun n : Nat => n) ≠ (fun v => v) := by
  intro h
  have h7 : none = some 7 := congrFun h (some 7)
  cases h7
-- #endregion

-- #region no_functor
theorem no_functor : ¬ ∃ F : Functor Type Type, ∀ A, F.obj A = (A → Empty) := by
  intro ⟨F, h⟩
  let k : Empty → Unit := fun _ => ()
  -- F.map k, read as a function between the types we are told about
  have k' : (Empty → Empty) → (Unit → Empty) :=
    cast (by rw [← h Empty, ← h Unit]; rfl) (F.map (A := Empty) (B := Unit) k)
  exact (k' (fun e => e) ()).elim
-- #endregion

-- #region twist
def twist (s : (A : Type) → Option A → Option A)
    (ss : ∀ (A : Type) (v : Option A), s A (s A v) = v) : Functor Type Type where
  obj := Option
  map {A B} f := fun v => s B (optionMap f (s A v))
  map_id := by
    intro A; funext v
    show s A (optionMap (fun a => a) (s A v)) = v
    have h : optionMap (fun a : A => a) (s A v) = s A v :=
      congrFun (optionFunctor.map_id A) (s A v)
    rw [h, ss]
  map_comp := by
    intro A B X g f; funext v
    show s X (optionMap (fun a => g (f a)) (s A v))
       = s X (optionMap g (s B (s B (optionMap f (s A v)))))
    rw [ss]
    exact congrArg (s X) (congrFun (optionFunctor.map_comp g f) (s A v))
-- #endregion

-- #region swap
/-- Swap `none` and `some 0`, leave the other values alone. -/
def swapNat : Option Nat → Option Nat
  | none         => some 0
  | some 0       => none
  | some (n + 1) => some (n + 1)

open Classical in
/-- Do that at the type `Nat`, and nothing at all other types. Asking "is `A` equal to `Nat`?"
needs a classical axiom, so Lean marks this as something no program can run. -/
noncomputable def swapAt (A : Type) : Option A → Option A :=
  if h : A = Nat then h ▸ swapNat else fun v => v
-- #endregion

theorem swapAt_nat : swapAt Nat = swapNat := by simp [swapAt]

theorem swapAt_other {A : Type} (h : A ≠ Nat) (v : Option A) : swapAt A v = v := by
  simp [swapAt, h]

theorem swapAt_twice (A : Type) (v : Option A) : swapAt A (swapAt A v) = v := by
  by_cases h : A = Nat
  · subst h
    rw [swapAt_nat]
    match v with
    | none => rfl
    | some 0 => rfl
    | some (n + 1) => rfl
  · rw [swapAt_other h, swapAt_other h]

/-- A lawful functor on `Type` with the object map `Option`, which sends `none` to `some 0`
when mapping a function from `Bool` to `Nat`. -/
theorem adhoc (f : Bool → Nat) :
    (twist swapAt swapAt_twice).map (A := Bool) (B := Nat) f none = some 0 := by
  have h : Bool ≠ Nat := by
    intro e
    -- in Bool, among any three values two are equal; carry that over to Nat
    have three : ∀ x y z : Bool, x = y ∨ y = z ∨ x = z := by decide
    rw [e] at three
    have := three 0 1 2
    omega
  show swapAt Nat (optionMap f (swapAt Bool none)) = some 0
  rw [swapAt_other h, swapAt_nat]
  rfl

end Cats.I.L6_1.Solutions
