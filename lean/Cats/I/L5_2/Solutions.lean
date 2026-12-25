/-
Lecture 5.2: SOLUTIONS. Spoilers! Work in `Exercises.lean` first.
-/
import Cats.I.L5_2.Defs
namespace Cats.I.L5_2.Solutions
open Cats.I.L5_2

variable {A B C : Type}

-- #region assoc
def prodAssoc : A × (B × C) ≅ (A × B) × C where
  to   := fun (a, (b, c)) => ((a, b), c)
  back := fun ((a, b), c) => (a, (b, c))
  back_to := fun (_, (_, _)) => rfl
  to_back := fun ((_, _), _) => rfl

def sumAssoc : A ⊕ (B ⊕ C) ≅ (A ⊕ B) ⊕ C where
  to   | .inl a        => .inl (.inl a)
       | .inr (.inl b) => .inl (.inr b)
       | .inr (.inr c) => .inr c
  back | .inl (.inl a) => .inl a
       | .inl (.inr b) => .inr (.inl b)
       | .inr c        => .inr (.inr c)
  back_to | .inl _ | .inr (.inl _) | .inr (.inr _) => rfl
  to_back | .inl (.inl _) | .inl (.inr _) | .inr _ => rfl
-- #endregion

-- #region zero
def sumEmpty : A ⊕ Empty ≅ A where
  to   | .inl a => a
       | .inr v => nomatch v      -- v : Empty, so there is no case to write
  back a := .inl a
  back_to | .inl _ => rfl
          | .inr v => nomatch v
  to_back _ := rfl

def prodEmpty : A × Empty ≅ Empty where
  to      := fun (_, v) => nomatch v
  back v  := nomatch v
  back_to := fun (_, v) => nomatch v
  to_back v := nomatch v
-- #endregion

-- #region distrib
def distrib : A × (B ⊕ C) ≅ (A × B) ⊕ (A × C) where
  to   | (a, .inl b) => .inl (a, b)
       | (a, .inr c) => .inr (a, c)
  back | .inl (a, b) => (a, .inl b)
       | .inr (a, c) => (a, .inr c)
  back_to | (_, .inl _) => rfl
          | (_, .inr _) => rfl
  to_back | .inl (_, _) => rfl
          | .inr (_, _) => rfl
-- #endregion

-- #region no_negatives
def noNegatives (e : A ⊕ B ≅ Empty) : A ≅ Empty where
  to a      := e.to (.inl a)
  back v    := nomatch v
  back_to a := nomatch e.to (.inl a)
  to_back v := nomatch v
-- #endregion

-- #region hotel
def hotel : Unit ⊕ Nat ≅ Nat where
  to   | .inl () => 0
       | .inr n  => n + 1
  back | 0     => .inl ()
       | n + 1 => .inr n
  back_to | .inl () => rfl
          | .inr _  => rfl
  to_back | 0     => rfl
          | _ + 1 => rfl
-- #endregion

-- #region inhabited
theorem nonempty_sum : Nonempty (A ⊕ B) ↔ Nonempty A ∨ Nonempty B := by
  constructor
  · intro ⟨x⟩
    cases x with
    | inl a => exact Or.inl ⟨a⟩
    | inr b => exact Or.inr ⟨b⟩
  · intro h
    cases h with
    | inl ha => obtain ⟨a⟩ := ha; exact ⟨.inl a⟩
    | inr hb => obtain ⟨b⟩ := hb; exact ⟨.inr b⟩
-- #endregion

-- #region list_eq
def listEq : MyList A ≅ Unit ⊕ (A × MyList A) where
  to   | .nil       => .inl ()
       | .cons a as => .inr (a, as)
  back | .inl ()      => .nil
       | .inr (a, as) => .cons a as
  back_to | .nil      => rfl
          | .cons _ _ => rfl
  to_back | .inl ()     => rfl
          | .inr (_, _) => rfl
-- #endregion

-- #region unfold
/-- `n` rounds of substitution: a list is either shorter than `n`,
or it consists of `n` elements followed by another list. -/
def unfold : (n : Nat) → (MyList A ≅ Shorter A n ⊕ (Pow A n × MyList A))
  | 0 =>                                     -- L ≅ 0 + 1 × L
      (prodUnit.symm.trans prodComm).trans (sumEmpty.symm.trans sumComm)
  | n + 1 =>
      listEq.trans <|                        -- 1 + A × L
      (sumCongr (.refl Unit) (prodCongr (.refl A) (unfold n))).trans <|
                                             -- 1 + A × (Sₙ + Aⁿ × L)
      (sumCongr (.refl Unit) distrib).trans <|
                                             -- 1 + (A × Sₙ + A × (Aⁿ × L))
      sumAssoc.trans <|                      -- (1 + A × Sₙ) + A × (Aⁿ × L)
      sumCongr (.refl _) prodAssoc           -- (1 + A × Sₙ) + (A × Aⁿ) × L
-- #endregion

-- #region series
def toSeries : MyList A → (n : Nat) × Pow A n
  | .nil       => ⟨0, ()⟩
  | .cons a as => ⟨(toSeries as).1 + 1, (a, (toSeries as).2)⟩

def ofPow : (n : Nat) → Pow A n → MyList A
  | 0,     ()      => .nil
  | n + 1, (a, as) => .cons a (ofPow n as)

theorem ofPow_toSeries : ∀ l : MyList A, ofPow (toSeries l).1 (toSeries l).2 = l
  | .nil       => rfl
  | .cons a as => congrArg (MyList.cons a) (ofPow_toSeries as)

theorem toSeries_ofPow : ∀ (n : Nat) (p : Pow A n), toSeries (ofPow n p) = ⟨n, p⟩
  | 0,     ()      => rfl
  | n + 1, (a, as) => by simp only [ofPow, toSeries]; rw [toSeries_ofPow n as]

def series : MyList A ≅ (n : Nat) × Pow A n where
  to      := toSeries
  back    := fun ⟨n, p⟩ => ofPow n p
  back_to := ofPow_toSeries
  to_back := fun ⟨n, p⟩ => toSeries_ofPow n p
-- #endregion

-- #region streams
/-- Finite lists and infinite sequences together. -/
def Colist (A : Type) : Type := MyList A ⊕ (Nat → A)

/-- Put `a` in front of the infinite sequence `s`. -/
def push (a : A) (s : Nat → A) : Nat → A
  | 0     => a
  | n + 1 => s n

def colistEq : Colist A ≅ Unit ⊕ (A × Colist A) where
  to   | .inl .nil         => .inl ()
       | .inl (.cons a as) => .inr (a, .inl as)
       | .inr s            => .inr (s 0, .inr (fun n => s (n + 1)))
  back | .inl ()           => .inl .nil
       | .inr (a, .inl as) => .inl (.cons a as)
       | .inr (a, .inr s)  => .inr (push a s)
  back_to
       | .inl .nil         => rfl
       | .inl (.cons _ _)  => rfl
       | .inr s            => congrArg Sum.inr (by funext n; cases n <;> rfl)
  to_back
       | .inl ()           => rfl
       | .inr (_, .inl _)  => rfl
       | .inr (_, .inr _)  => rfl
-- #endregion

-- #region no_base
/-- The type equation `X = A × X`, handed to Lean as it stands. -/
inductive NoBase (A : Type) where
  | mk (head : A) (tail : NoBase A)

/-- Useful: a function out of `NoBase A` may call itself on the tail. -/
def NoBase.absurd : NoBase A → Empty
  | .mk _ tail => tail.absurd

def noBase : NoBase A ≅ Empty where
  to        := NoBase.absurd
  back v    := nomatch v
  back_to x := nomatch x.absurd
  to_back v := nomatch v
-- #endregion

-- #region routes
/-- Two routes from `A × (B × (C × D))` to `((A × B) × C) × D`. -/
theorem routes {D : Type} (x : A × (B × (C × D))) :
    prodAssoc.to (prodAssoc.to x)
      = (prodCongr prodAssoc (.refl D)).to
          (prodAssoc.to ((prodCongr (.refl A) prodAssoc).to x)) := rfl
-- #endregion

end Cats.I.L5_2.Solutions
