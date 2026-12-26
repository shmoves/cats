/-
Lecture III 7.2: SOLUTIONS.
-/
import Cats.III.L7_2.Defs
namespace Cats.III.L7_2.Solutions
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
  have h : ∀ v : D.obj a, (ofFunctor D).lmap (a := b) (a' := a) f v = v := fun v => congrFun (D.map_id a) v
  constructor
  · intro e v; exact ((congrArg (i a) (h v)).symm.trans (e v)).symm
  · intro e v; exact (congrArg (i a) (h v)).trans (e v).symm
-- #endregion

-- #region cyclic
/-- A cowedge under the hom-functor cannot tell `g ⊚ f` from `f ⊚ g`. -/
theorem cyclic {S : Type} (W : Cowedge (homProf C) S) {a b : C} (f : a ⟶ b) (g : b ⟶ a) :
    W.leg a (g ⊚ f) = W.leg b (f ⊚ g) := by
  have e : W.leg a (𝟙 a ⊚ (g ⊚ f)) = W.leg b (f ⊚ (g ⊚ 𝟙 b)) := W.cowedge f g
  rw [Category.id_comp, Category.comp_id] at e
  exact e
-- #endregion

-- #region hidden_read
/-- Hidden states with a function to `Nat`: if they answer the same number, they are equal. -/
theorem same_answer {X Y : Type} (x : X) (f : X → Nat) (y : Y) (g : Y → Nat) (h : f x = g y) :
    inj (P := pend Nat (Functor.id Type)) X (f, x) = inj (P := pend Nat (Functor.id Type)) Y (g, y) := by
  have p := start_finish (inj (P := pend Nat (Functor.id Type)) X (f, x))
  have q := start_finish (inj (P := pend Nat (Functor.id Type)) Y (g, y))
  exact p.symm.trans ((congrArg start h).trans q)
-- #endregion

-- #region chain
/-- The two directions of the calculation are inverse. -/
theorem down_upwards (a : C) (F : Functor C Type) (s : Type) (t : F.obj a → s) :
    down a F s (upwards a F s t) = t :=
  funext fun q => congrArg t (congrFun (F.map_id a) q)

theorem upwards_down (a : C) (F : Functor C Type) (s : Type) (h : Coend (pend a F) → s) :
    upwards a F s (down a F s h) = h :=
  funext (Coend.ind fun x r => congrArg h (start_finish (inj x r)))
-- #endregion

-- #region apply_tests
/-- The co-Yoneda lemma as the last line of the calculation, for a small category. -/
theorem coyoneda_by_tests {J : Type} [Category.{0, 0} J] (a : J) (F : Functor J Type) :
    (∀ q : F.obj a, finish (start q) = q) ∧ (∀ p : Coend (pend a F), start (finish p) = p) :=
  same_tests (fun s => down a F s) (fun s => upwards a F s)
    (fun s t => down_upwards a F s t) (fun s h => upwards_down a F s h)
    (fun g h => down_natural a F g h)
-- #endregion

-- #region times_set
/-- A fixed factor may be moved out of a coend ... -/
def factorOut {S : Type} {P : Prof C} : Coend (both (constProf C S) P) → S × Coend P :=
  Coend.elim ⟨fun a r => (r.1, inj a r.2), fun f r =>
    Prod.ext rfl ((Coend.cowedge P).cowedge f r.2)⟩

/-- ... and into it. -/
def factorIn {S : Type} {P : Prof C} (p : S × Coend P) : Coend (both (constProf C S) P) :=
  Coend.elim (P := P) ⟨fun a r => inj a (p.1, r), fun f r =>
    (Coend.cowedge (both (constProf C S) P)).cowedge f (p.1, r)⟩ p.2

theorem factor_in_out {S : Type} {P : Prof C} (q : Coend (both (constProf C S) P)) :
    factorIn (factorOut q) = q :=
  Coend.ind (M := fun q => factorIn (factorOut q) = q) (fun _ _ => rfl) q

theorem factor_out_in {S : Type} {P : Prof C} (p : S × Coend P) :
    factorOut (factorIn p) = p := 
  Coend.ind (M := fun q => factorOut (factorIn (p.1, q)) = (p.1, q)) (fun _ _ => rfl) p.2
-- #endregion

section
universe u₁ u₃
variable {A : Type u₁} [Category.{u₁, 0} A] {E : Type u₃} [Category.{u₃, 0} E]

-- #region middle
/-- Forget the reasons, and the composite of two profunctors is the composite of two relations. -/
theorem related_through (P : ProfBetween A C) (Q : ProfBetween C E) (a : A) (e : E) :
    Nonempty (Coend (through P Q a e)) ↔ ∃ x, Related P a x ∧ Related Q x e := by
  constructor
  · rintro ⟨q⟩
    exact Coend.ind (P := through P Q a e) (M := fun _ => ∃ x, Related P a x ∧ Related Q x e)
      (fun x r => ⟨x, ⟨r.1⟩, ⟨r.2⟩⟩) q
  · rintro ⟨x, ⟨p⟩, ⟨q⟩⟩
    exact ⟨inj x (p, q)⟩
-- #endregion
end

-- #region lists
open Cats.III.L5_2 in
/-- The normal form of a filled word has the same list. -/
theorem toList_ofList {X : Type} (xs : List X) : toList (ofList xs) = xs := by
  show (List.finRange xs.length).map xs.get = xs
  apply List.ext_getElem <;> simp

open Cats.III.L5_2 in
/-- Every filled word is glued to its normal form, by one renaming. -/
theorem ofList_toList {X : Type} (q : Free monTheory X) : ofList (toList q) = q := by
  refine Coend.ind (M := fun q => ofList (toList q) = q) (fun n (t, v) => ?_) q
  -- the word is an arrow into 1, so it is `word w`
  obtain ⟨w, rfl⟩ : ∃ w, t = word w := ⟨t 0, funext fun | 0 => rfl⟩
  -- place `i` of the normal form is renamed to the letter that stands there
  have len : (w.map v).length = w.length := List.length_map v
  have e := rename (T := monTheory) (fun i => w.get (Fin.cast len i)) (word (List.finRange (w.map v).length)) v
  have values : rewire (fun i => w.get (Fin.cast len i)) v = (w.map v).get := by
    funext i; simp [rewire]
  have letters : monTheory.after (word (List.finRange (w.map v).length))
      (monTheory.wire fun i => w.get (Fin.cast len i)) = word w := by
    funext i
    show ((List.finRange (w.map v).length).flatMap fun i => [w.get (Fin.cast len i)]) = w
    rw [← List.map_eq_flatMap]
    apply List.ext_getElem <;> simp
  rw [values, letters] at e
  exact e
-- #endregion

-- #region bare
/-- No operations: fetch the value. -/
def fetch {X : Type} : Free bareTheory X → X :=
  Coend.elim ⟨fun _ r => r.2 (r.1 0), fun _ _ => rfl⟩

def only {X : Type} (x : X) : Free bareTheory X := inj ⟨1⟩ (fun i => i, fun _ => x)

theorem only_fetch {X : Type} (q : Free bareTheory X) : only (fetch q) = q := by
  refine Coend.ind (M := fun q => only (fetch q) = q) (fun n (t, v) => ?_) q
  have e := rename (T := bareTheory) (X := X) (m := 1) t (fun i => i) v
  have values : rewire t v = fun _ => v (t 0) := funext fun | 0 => rfl
  rw [values] at e
  exact e
-- #endregion

end Cats.III.L7_2.Solutions
