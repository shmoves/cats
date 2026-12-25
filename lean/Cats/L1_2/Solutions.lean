/-
Lecture 1.2: SOLUTIONS. Spoilers! Work in `Exercises.lean` first.
-/
import Cats.L1_2.Defs
namespace Cats.L1_2.Solutions
open Cats Cats.L1_2

universe u v
variable {Obj : Type u} [Category.{u, v} Obj]

/-! ### Russell and the barber: one argument -/

-- #region no_barber
/-- Read `shaves b x` as "b shaves x". Nobody shaves exactly those who do not shave themselves.
Read `rel b x` as "x is an element of b" instead, and this is Russell's paradox. -/
theorem no_barber {X : Type} (rel : X → X → Prop) :
    ¬ ∃ b, ∀ x, rel b x ↔ ¬ rel x x := by
  intro ⟨b, h⟩
  have hb : rel b b ↔ ¬ rel b b := h b      -- the fatal question: ask about b itself
  have no : ¬ rel b b := fun yes => hb.mp yes yes
  exact no (hb.mpr no)
-- #endregion

/-! ### Identities, in any category -/

-- #region id_unique
/-- An arrow `e` that behaves like an identity on the left is the identity. -/
theorem id_unique {A : Obj} (e : A ⟶ A)
    (he : ∀ {X : Obj} (f : X ⟶ A), e ⊚ f = f) : e = 𝟙 A := by
  calc e = e ⊚ 𝟙 A := (Category.comp_id e).symm     -- 𝟙 A is a right identity
    _    = 𝟙 A     := he (𝟙 A)                      -- e is a left identity
-- #endregion

-- #region sub_identity
/-- For subtraction, `0` is an identity on the right... -/
theorem sub_right_identity : ∀ x : Int, x - 0 = x := by
  intro x
  omega

/-- ...but nothing is an identity on the left. -/
theorem sub_no_left_identity : ¬ ∃ e : Int, ∀ x : Int, e - x = x := by
  intro ⟨e, h⟩
  have h0 : e - 0 = 0 := h 0
  have h1 : e - 1 = 1 := h 1
  omega                         -- e = 0 and e = 2 cannot both hold
-- #endregion

/-! ### Associativity, in any category -/

-- #region four
/-- Moving all brackets of a chain of four arrows. Useful: `Category.assoc`. -/
theorem four {A B C D E : Obj} (f : A ⟶ B) (g : B ⟶ C) (h : C ⟶ D) (k : D ⟶ E) :
    ((k ⊚ h) ⊚ g) ⊚ f = k ⊚ (h ⊚ (g ⊚ f)) := by
  calc ((k ⊚ h) ⊚ g) ⊚ f = (k ⊚ h) ⊚ (g ⊚ f) := Category.assoc (k ⊚ h) g f
    _                    = k ⊚ (h ⊚ (g ⊚ f)) := Category.assoc k h (g ⊚ f)
-- #endregion

-- #region reassoc
def right {A B C : Type} : (A × B) × C → A × (B × C) := fun ((a, b), c) => (a, (b, c))
def left  {A B C : Type} : A × (B × C) → (A × B) × C := fun (a, (b, c)) => ((a, b), c)

theorem left_right {A B C : Type} (p : (A × B) × C) : left (right p) = p := rfl
theorem right_left {A B C : Type} (q : A × (B × C)) : right (left q) = q := rfl
-- #endregion

/-! ### Building a category -/

-- #region additive
instance additive : Category One where
  Hom _ _  := Nat
  id _     := 0
  comp m n := m + n
  id_comp n   := Nat.zero_add n           -- 0 + n = n
  comp_id n   := Nat.add_zero n           -- n + 0 = n
  assoc k m n := Nat.add_assoc k m n      -- (k + m) + n = k + (m + n)
-- #endregion

/-! ### Functions from a type to itself -/

-- #region not_not_id
/-- `not` maps `Bool` to `Bool`, but it is not the identity... -/
theorem not_ne_id : (fun b : Bool => !b) ≠ (fun b => b) := by
  intro h
  have : (!true) = true := congrFun h true    -- equal functions agree at `true`
  contradiction                               -- but `!true` is `false`

/-- ...although doing it twice is. -/
theorem not_comp_not : (fun b : Bool => !b) ∘ (fun b => !b) = (fun b => b) := by
  funext b
  cases b <;> rfl
-- #endregion

/-! ### Groupoids: one equation for everyone gives both -/

-- #region one_sided
/-- If *every* arrow can be undone in the sense `g ⊚ f = 𝟙 A`,
then the other equation, `f ⊚ g = 𝟙 B`, comes for free. -/
theorem one_sided (undo : ∀ {A B : Obj} (f : A ⟶ B), ∃ g : B ⟶ A, g ⊚ f = 𝟙 A)
    {A B : Obj} (f : A ⟶ B) : ∃ g : B ⟶ A, g ⊚ f = 𝟙 A ∧ f ⊚ g = 𝟙 B := by
  obtain ⟨g, gf⟩ := undo f            -- g undoes f
  obtain ⟨k, kg⟩ := undo g            -- and k undoes g
  have kf : k = f := by
    calc k = k ⊚ 𝟙 A     := (Category.comp_id k).symm
      _    = k ⊚ (g ⊚ f) := by rw [gf]
      _    = (k ⊚ g) ⊚ f := (Category.assoc k g f).symm
      _    = 𝟙 B ⊚ f     := by rw [kg]
      _    = f           := Category.id_comp f
  refine ⟨g, gf, ?_⟩
  rw [← kf]                           -- the goal becomes k ⊚ g = 𝟙 B
  exact kg
-- #endregion

end Cats.L1_2.Solutions
