/-
Lecture 4.1: SOLUTIONS. Spoilers! Work in `Exercises.lean` first.
-/
import Cats.I.L4_1.Defs
namespace Cats.I.L4_1.Solutions
open Cats Cats.I.L2_1 Cats.I.L4_1

universe u v
variable {Obj : Type u} [Category.{u, v} Obj]

/-! ### Elements and arrows describe the same sets -/

-- #region terminal_iff
theorem terminal_iff (S : Type) :
    IsTerminal (Obj := Type) S ↔ ∃ s : S, ∀ t : S, t = s := by
  constructor
  · intro h
    obtain ⟨f⟩ := h.exist Unit               -- an arrow from Unit picks an element
    refine ⟨f (), ?_⟩
    intro t                                  -- a second element t is a second arrow
    exact congrFun (h.unique Unit (fun _ => t) f) ()
  · intro ⟨s, hs⟩
    constructor
    · intro X; exact ⟨fun _ => s⟩
    · intro X f g
      funext x
      calc f x = s := hs (f x)
        _      = g x := (hs (g x)).symm
-- #endregion

-- #region initial_iff
theorem initial_iff (S : Type) :
    IsInitial (Obj := Type) S ↔ ¬ Nonempty S := by
  constructor
  · intro h ⟨s⟩
    obtain ⟨f⟩ := h.exist Empty              -- an arrow S ⟶ Empty
    exact (f s).elim                         -- would send s to an element of Empty
  · intro no
    constructor
    · intro X; exact ⟨fun s => (no ⟨s⟩).elim⟩
    · intro X f g
      funext s
      exact (no ⟨s⟩).elim
-- #endregion

/-! ### Orders -/

-- #region nat_no_terminal
theorem nat_no_terminal (T : NatLe) : ¬ IsTerminal T := by
  intro h
  obtain ⟨f⟩ := h.exist ⟨T.n + 1⟩            -- a proof of T.n + 1 ≤ T.n, in a box
  exact Nat.not_succ_le_self T.n f.down

theorem zero_initial : IsInitial (⟨0⟩ : NatLe) where
  exist X      := ⟨⟨Nat.zero_le X.n⟩⟩
  unique _ := fun ⟨_⟩ ⟨_⟩ => rfl          -- two proofs of one fact are equal
-- #endregion

/-! ### Uniqueness, in any category -/

-- #region initial_iso
theorem initial_iso {A B : Obj} (hA : IsInitial A) (hB : IsInitial B) :
    ∃ f : A ⟶ B, IsIso f ∧ ∀ f' : A ⟶ B, IsIso f' → f' = f := by
  obtain ⟨f⟩ := hA.exist B
  obtain ⟨g⟩ := hB.exist A
  refine ⟨f, ⟨g, hA.unique A _ _, hB.unique B _ _⟩, ?_⟩
  intro f' _
  exact hA.unique B f' f
-- #endregion

-- #region terminal_of_iso
theorem terminal_of_iso {T S : Obj} (hT : IsTerminal T) (i : T ⟶ S)
    (hi : IsIso i) : IsTerminal S := by
  obtain ⟨j, _, ij⟩ := hi                    -- ij : i ⊚ j = 𝟙 S
  constructor
  · intro X
    obtain ⟨f⟩ := hT.exist X
    exact ⟨i ⊚ f⟩
  · intro X f g
    calc f = (i ⊚ j) ⊚ f := by rw [ij, Category.id_comp]
      _    = i ⊚ (j ⊚ f) := Category.assoc ..
      _    = i ⊚ (j ⊚ g) := by rw [hT.unique X (j ⊚ f) (j ⊚ g)]
      _    = (i ⊚ j) ⊚ g := (Category.assoc ..).symm
      _    = g           := by rw [ij, Category.id_comp]
-- #endregion

-- #region from_terminal_mono
theorem from_terminal_mono {T A : Obj} (hT : IsTerminal T) (x : T ⟶ A) :
    Mono x := by
  intro C g₁ g₂ _
  exact hT.unique C g₁ g₂
-- #endregion

/-! ### The opposite category -/

-- #region op_terminal
theorem op_terminal (A : Obj) : IsTerminal (Op.mk A) ↔ IsInitial A := by
  constructor
  · intro h
    exact ⟨fun X => h.exist ⟨X⟩, fun X => h.unique ⟨X⟩⟩
  · intro h
    exact ⟨fun X => h.exist X.unop, fun X => h.unique X.unop⟩
-- #endregion

-- #region by_duality
/-- `initial_iso` again, without repeating the proof: apply `terminal_iso` in the opposite
category. A and B trade places, because an arrow `B ⟶ A` over there is an arrow `A ⟶ B` here. -/
theorem initial_iso_by_duality {A B : Obj} (hA : IsInitial A) (hB : IsInitial B) :
    ∃ f : A ⟶ B, IsIso f ∧ ∀ f' : A ⟶ B, IsIso f' → f' = f := by
  obtain ⟨f, ⟨g, gf, fg⟩, only⟩ :=
    terminal_iso ((op_terminal B).mpr hB) ((op_terminal A).mpr hA)
  exact ⟨f, ⟨g, fg, gf⟩, fun f' ⟨g', p, q⟩ => only f' ⟨g', q, p⟩⟩
-- #endregion

/-! ### When the two coincide -/

-- #region terminal_to_initial
theorem terminal_to_initial {T I : Obj} (hT : IsTerminal T) (hI : IsInitial I)
    (z : T ⟶ I) : IsIso z := by
  obtain ⟨a⟩ := hT.exist I
  exact ⟨a, hT.unique T _ _, hI.unique I _ _⟩
-- #endregion

-- #region partial_zero
theorem partial_initial : IsInitial (⟨Empty⟩ : Partial) where
  exist _      := ⟨fun x => x.elim⟩
  unique _ _ _ := by funext x; exact x.elim

theorem partial_terminal : IsTerminal (⟨Empty⟩ : Partial) where
  exist _      := ⟨fun _ => none⟩            -- never answer
  unique _ f g := by
    funext x
    cases f x with
    | some e => exact e.elim                 -- there is no e : Empty
    | none =>
      cases g x with
      | some e => exact e.elim
      | none   => rfl
-- #endregion

-- #region logged_no_terminal
theorem logged_no_terminal (T : Logged) : ¬ IsTerminal T := by
  intro h
  obtain ⟨f⟩ := h.exist ⟨Unit⟩
  -- the same value, with a longer log
  have e := congrFun (h.unique ⟨Unit⟩ f (fun u => ((f u).1, (f u).2 ++ "!"))) ()
  have len : (f ()).2.length = ((f ()).2 ++ "!").length :=
    congrArg (fun p => p.2.length) e
  rw [String.length_append] at len
  have one : "!".length = 1 := rfl
  omega
-- #endregion

end Cats.I.L4_1.Solutions
