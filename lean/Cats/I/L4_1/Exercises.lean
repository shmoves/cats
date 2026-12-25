/-
Lecture 4.1: EXERCISES. Replace each `sorry` with a proof.

Open the `lean/` folder in VS Code (with the Lean 4 extension), or run `lake build` in it.
A finished proof makes the "declaration uses `sorry`" warning disappear.

Notation:  `A ⟶ B` arrow (\hom)   `g ⊚ f` g after f (\oo)   `𝟙 A` identity (\b1)

If `h : IsTerminal T`, then
  `obtain ⟨f⟩ := h.exist X`   gives you an arrow `f : X ⟶ T`
  `h.unique X f g`            is a proof of `f = g`, for any two arrows `f g : X ⟶ T`
To prove `IsTerminal T`, write `constructor`. You get one goal for `exist`, one for `unique`.
A goal `Nonempty (X ⟶ T)` is closed by `exact ⟨some arrow⟩`.
-/
import Cats.I.L4_1.Defs
namespace Cats.I.L4_1.Exercises
open Cats Cats.I.L2_1 Cats.I.L4_1

universe u v
variable {Obj : Type u} [Category.{u, v} Obj]

/-! ### Elements and arrows describe the same sets -/

-- #region terminal_iff
/-- Left to right: test the terminal object against `Unit`.
Useful: from `e : f = g` between functions, `congrFun e x : f x = g x`. -/
theorem terminal_iff (S : Type) :
    IsTerminal (Obj := Type) S ↔ ∃ s : S, ∀ t : S, t = s := by
  sorry
-- #endregion

-- #region initial_iff
/-- `Nonempty S` says "S has an element". `¬ P` means `P → False`, so `intro` works on it.
Useful: from `x : Empty` or `x : False`, `x.elim` proves anything. -/
theorem initial_iff (S : Type) :
    IsInitial (Obj := Type) S ↔ ¬ Nonempty S := by
  sorry
-- #endregion

/-! ### Orders -/

-- #region nat_no_terminal
/-- A `NatLe` is a boxed number: `⟨5⟩ : NatLe`, and `T.n` is the number inside `T`.
Useful: `Nat.not_succ_le_self n : ¬ n + 1 ≤ n`. -/
theorem nat_no_terminal (T : NatLe) : ¬ IsTerminal T := by
  sorry

/-- Useful: `Nat.zero_le n : 0 ≤ n`. An arrow is a boxed proof, `⟨p⟩`. -/
theorem zero_initial : IsInitial (⟨0⟩ : NatLe) := by
  sorry
-- #endregion

/-! ### Uniqueness, in any category -/

-- #region initial_iso
theorem initial_iso {A B : Obj} (hA : IsInitial A) (hB : IsInitial B) :
    ∃ f : A ⟶ B, IsIso f ∧ ∀ f' : A ⟶ B, IsIso f' → f' = f := by
  sorry
-- #endregion

-- #region terminal_of_iso
theorem terminal_of_iso {T S : Obj} (hT : IsTerminal T) (i : T ⟶ S)
    (hi : IsIso i) : IsTerminal S := by
  sorry
-- #endregion

-- #region from_terminal_mono
theorem from_terminal_mono {T A : Obj} (hT : IsTerminal T) (x : T ⟶ A) :
    Mono x := by
  sorry
-- #endregion

/-! ### The opposite category -/

-- #region op_terminal
/-- An arrow in `Op Obj` *is* an arrow of `Obj`, so no conversion is needed.
`⟨X⟩ : Op Obj` wraps an object, `X.unop` unwraps it. -/
theorem op_terminal (A : Obj) : IsTerminal (Op.mk A) ↔ IsInitial A := by
  sorry
-- #endregion

/-! ### When the two coincide -/

-- #region terminal_to_initial
theorem terminal_to_initial {T I : Obj} (hT : IsTerminal T) (hI : IsInitial I)
    (z : T ⟶ I) : IsIso z := by
  sorry
-- #endregion

-- #region partial_zero
theorem partial_initial : IsInitial (⟨Empty⟩ : Partial) := by
  sorry

/-- To look at both cases of a value `f x : Option Empty`, use `cases f x with`. -/
theorem partial_terminal : IsTerminal (⟨Empty⟩ : Partial) := by
  sorry
-- #endregion

-- #region logged_no_terminal
/-- If `f` is an arrow to `T`, find a second one that differs in its log.
Useful: `String.length_append`, and `omega` for arithmetic. -/
theorem logged_no_terminal (T : Logged) : ¬ IsTerminal T := by
  sorry
-- #endregion

end Cats.I.L4_1.Exercises
