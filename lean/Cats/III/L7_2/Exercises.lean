/-
Lecture III 7.2: EXERCISES. Replace each `sorry` with a proof or a definition.

Open the `lean/` folder in VS Code (with the Lean 4 extension), or run `lake build` in it.
A finished exercise makes the "declaration uses `sorry`" warning disappear.

From `Cats.III.L7_2.Defs`:
  `inj a r : Coend P`          the element `r` of `P.at a a`, put into the coend
  `(Coend.cowedge P).cowedge f r : inj a (P.lmap f r) = inj b (P.rmap f r)`     one gluing
  `Coend.elim W`               the function out of the coend that belongs to the cowedge `W`
  `Coend.ind (M := …) h q`     to prove `M q` for all `q`, prove `M (inj a r)` for all `a`, `r`
  `pend a F`                   the integrand `C(x, a) × F y`, with `start` and `finish`
  `start_finish`, `finish_start`  the co-Yoneda lemma
  `down`, `upwards`            the calculation, in both directions
  `same_tests`                 its last step
  `through P Q a e`            two reasons in a row, `P(a, y) × Q(x, e)`
  `Free T X`                   the coend for the theory `T`; `rename g t v` is one gluing in it
From III 6.1: `Related P a x` says that `P.at a x` has an element. It is `Nonempty (P.at a x)`.
From III 6.2: `ofFunctor D` ignores its left side.
-/
import Cats.III.L7_2.Defs
namespace Cats.III.L7_2.Exercises
open Cats Cats.III.L7_2
open Cats.III.L5_1 (Pow)
open Cats.III.L5_2 (monTheory bareTheory FinSk rewire Word word)
open Cats.III.L6_1 (ProfBetween Related)
open Cats.III.L6_2 (constProf ofFunctor)
open Cats.III.L7_1 (both evalTo spreadTo)

universe u w

variable {C : Type u} [Category.{u, 0} C]

-- #region colimit
/-- For a functor `D` that has no left side, the cowedge condition is that of a cocone. -/
theorem cowedge_iff_cocone (D : Functor C Type) {S : Type} (i : (a : C) → D.obj a → S)
    {a b : C} (f : a ⟶ b) :
    (∀ r : (ofFunctor D).at b a, i a ((ofFunctor D).lmap f r) = i b ((ofFunctor D).rmap f r)) ↔
      ∀ v : D.obj a, i b (D.map f v) = i a v := by
  -- lifting on the ignored side changes nothing
  have h : ∀ v : D.obj a, (ofFunctor D).lmap (a := b) (a' := a) f v = v := sorry
  sorry
-- #endregion

-- #region cyclic
/-- A cowedge under the hom-functor cannot tell `g ⊚ f` from `f ⊚ g`. -/
theorem cyclic {S : Type} (W : Cowedge (homProf C) S) {a b : C} (f : a ⟶ b) (g : b ⟶ a) :
    W.leg a (g ⊚ f) = W.leg b (f ⊚ g) := by
  have e : W.leg a (𝟙 a ⊚ (g ⊚ f)) = W.leg b (f ⊚ (g ⊚ 𝟙 b)) := sorry
  sorry
-- #endregion

-- #region hidden_read
/-- Hidden states with a function to `Nat`: if they answer the same number, they are equal. -/
theorem same_answer {X Y : Type} (x : X) (f : X → Nat) (y : Y) (g : Y → Nat) (h : f x = g y) :
    inj (P := pend Nat (Functor.id Type)) X (f, x) = inj (P := pend Nat (Functor.id Type)) Y (g, y) :=
  sorry
-- #endregion

-- #region chain
/-- The two directions of the calculation are inverse. -/
theorem down_upwards (a : C) (F : Functor C Type) (s : Type) (t : F.obj a → s) :
    down a F s (upwards a F s t) = t := sorry

theorem upwards_down (a : C) (F : Functor C Type) (s : Type) (h : Coend (pend a F) → s) :
    upwards a F s (down a F s h) = h := sorry
-- #endregion

-- #region apply_tests
/-- The co-Yoneda lemma as the last line of the calculation, for a small category. -/
theorem coyoneda_by_tests {J : Type} [Category.{0, 0} J] (a : J) (F : Functor J Type) :
    (∀ q : F.obj a, finish (start q) = q) ∧ (∀ p : Coend (pend a F), start (finish p) = p) :=
  sorry
-- #endregion

-- #region times_set
/-- A fixed factor may be moved out of a coend ... -/
def factorOut {S : Type} {P : Prof C} : Coend (both (constProf C S) P) → S × Coend P :=
  Coend.elim ⟨fun a r => sorry, sorry⟩

/-- ... and into it. -/
def factorIn {S : Type} {P : Prof C} (p : S × Coend P) : Coend (both (constProf C S) P) :=
  sorry

theorem factor_in_out {S : Type} {P : Prof C} (q : Coend (both (constProf C S) P)) :
    factorIn (factorOut q) = q := sorry

theorem factor_out_in {S : Type} {P : Prof C} (p : S × Coend P) :
    factorOut (factorIn p) = p := sorry
-- #endregion

section
universe u₁ u₃
variable {A : Type u₁} [Category.{u₁, 0} A] {E : Type u₃} [Category.{u₃, 0} E]

-- #region middle
/-- Forget the reasons, and the composite of two profunctors is the composite of two relations. -/
theorem related_through (P : ProfBetween A C) (Q : ProfBetween C E) (a : A) (e : E) :
    Nonempty (Coend (through P Q a e)) ↔ ∃ x, Related P a x ∧ Related Q x e := sorry
-- #endregion
end

-- #region lists
open Cats.III.L5_2 in
/-- The normal form of a filled word has the same list. -/
theorem toList_ofList {X : Type} (xs : List X) : toList (ofList xs) = xs := by
  show (List.finRange xs.length).map xs.get = xs
  sorry

open Cats.III.L5_2 in
/-- Every filled word is glued to its normal form, by one renaming. -/
theorem ofList_toList {X : Type} (q : Free monTheory X) : ofList (toList q) = q := by
  refine Coend.ind (M := fun q => ofList (toList q) = q) (fun n (t, v) => ?_) q
  -- the word is an arrow into 1, so it is `word w`
  obtain ⟨w, rfl⟩ : ∃ w, t = word w := ⟨t 0, funext fun | 0 => rfl⟩
  have len : (w.map v).length = w.length := List.length_map v
  -- place `i` of the normal form is renamed to … which letter?
  have e := rename (T := monTheory) (fun i => (sorry : Fin n.size)) (word (List.finRange (w.map v).length)) v
  sorry
-- #endregion

-- #region bare
/-- No operations: fetch the value. -/
def fetch {X : Type} : Free bareTheory X → X :=
  Coend.elim ⟨fun _ r => sorry, sorry⟩

def only {X : Type} (x : X) : Free bareTheory X := sorry

theorem only_fetch {X : Type} (q : Free bareTheory X) : only (fetch q) = q := sorry
-- #endregion

end Cats.III.L7_2.Exercises
