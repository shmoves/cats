/-
Lecture II 9.1: EXERCISES. Replace each `sorry`.

`l.get s`, `l.set s a`     read and write
`l ⋙ m`                    first into `S` with `l`, then on with `m`
`h : l.Lawful`             has the parts `h.getPut s`, `h.putGet s a`, `h.putPut s a b`
`gp : l.GetPut`            is a function: `gp s` is the equation at `s`

Useful: `rw [h]`, `rw [← h]`, `funext s`, `calc`, `congrFun h x`, `h.symm`, `h₁.trans h₂`, and
`show t`, which restates the goal as `t` if both compute to the same thing.
-/
import Cats.II.L9_1.Defs
namespace Cats.II.L9_1.Exercises
open Cats Cats.II.L9_1

/-! ### Building lenses -/

-- #region build
def townL : Lens Address String := sorry

def homeTownL : Lens Person String := sorry

-- #guard homeTownL.get ada == "Graz"
-- #guard (homeTownL.set ada "Linz").address.city == "Linz"
-- #guard (homeTownL.set ada "Linz").address.street.number == 7
-- #endregion

/-! ### The laws -/

-- #region set_same_twice
/-- Writing the same value twice is writing it once. PutPut is not needed for this. -/
theorem set_same_twice {S A : Type} (l : Lens S A) (gp : l.GetPut) (pg : l.PutGet) (s : S) (a : A) :
    l.set (l.set s a) a = l.set s a := sorry
-- #endregion

-- #region set_determines_get
/-- `get s` is the only value whose writing leaves `s` alone. -/
theorem set_fixes_iff {S A : Type} (l : Lens S A) (gp : l.GetPut) (pg : l.PutGet) (s : S) (a : A) :
    l.set s a = s ↔ a = l.get s := sorry

theorem set_determines_get {S A : Type} (l m : Lens S A) (gp : l.GetPut)
    (gp' : m.GetPut) (pg' : m.PutGet) (h : l.set = m.set) : l.get = m.get := sorry
-- #endregion

/-! ### Focus and rest -/

-- #region way_back
/-- From the fibre over `a` to the fibre over `b`, and back. -/
theorem way_back {S A : Type} (l : Lens S A) (h : l.Lawful) (s : S) (b : A) :
    l.set (l.set s b) (l.get s) = s := sorry
-- #endregion

-- #region no_length_lens
theorem no_length_lens : ¬ ∃ l : Lens (List Bool) Nat, l.Lawful ∧ l.get = List.length := sorry
-- #endregion

-- #region rest_at
/-- With a fixed `a₀`, the wholes that show `a₀` can serve as the rests. -/
def apartAt {S A : Type} (l : Lens S A) (h : l.Lawful) (a₀ : A) (s : S) : A × { c : S // l.get c = a₀ } :=
  (l.get s, ⟨l.set s a₀, h.putGet s a₀⟩)

def togetherAt {S A : Type} (l : Lens S A) (a₀ : A) (p : A × { c : S // l.get c = a₀ }) : S :=
  l.set p.2.1 p.1

theorem togetherAt_apartAt {S A : Type} (l : Lens S A) (h : l.Lawful) (a₀ : A) (s : S) :
    togetherAt l a₀ (apartAt l h a₀ s) = s := sorry

theorem apartAt_togetherAt {S A : Type} (l : Lens S A) (h : l.Lawful) (a₀ : A)
    (p : A × { c : S // l.get c = a₀ }) : apartAt l h a₀ (togetherAt l a₀ p) = p := sorry
-- #endregion

-- #region iso_lens
/-- An isomorphism is a lens whose `set` forgets the old whole. -/
def isoLens {S A : Type} (f : S → A) (g : A → S) : Lens S A where
  get     := f
  set _ a := g a

theorem isoLens_lawful {S A : Type} (f : S → A) (g : A → S) (h₁ : ∀ s, g (f s) = s)
    (h₂ : ∀ a, f (g a) = a) : (isoLens f g).Lawful := sorry

/-- Conversely: if `get` merges nothing, then `set` cannot depend on the old whole. -/
theorem set_forgets {S A : Type} (l : Lens S A) (h : l.Lawful) (inj : ∀ s t, l.get s = l.get t → s = t)
    (s t : S) (a : A) : l.set s a = l.set t a := sorry
-- #endregion

/-! ### Composition -/

-- #region sloppy_laws
theorem sloppy_putGet {S A B : Type} (a₀ : A) (l : Lens S A) (m : Lens A B) (hl : l.PutGet) (hm : m.PutGet) :
    (sloppy a₀ l m).PutGet := sorry

theorem sloppy_putPut {S A B : Type} (a₀ : A) (l : Lens S A) (m : Lens A B) (hl : l.PutPut) :
    (sloppy a₀ l m).PutPut := sorry
-- #endregion

-- #region over_laws
theorem over_id {S A : Type} (l : Lens S A) (h : l.GetPut) : l.over (fun a => a) = fun s => s := sorry

theorem over_comp {S A : Type} (l : Lens S A) (h : l.Lawful) (g f : A → A) :
    l.over (g ∘ f) = l.over g ∘ l.over f := sorry
-- #endregion

-- #region unit_terminal
/-- There is exactly one lawful lens into `Unit`. -/
def nothingL (S : Type) : Lens S Unit := sorry

theorem nothingL_lawful (S : Type) : (nothingL S).Lawful := sorry

theorem nothingL_unique {S : Type} (l : Lens S Unit) (h : l.Lawful) : l = nothingL S := sorry
-- #endregion

/-! ### Changing types -/

-- #region first_p
def firstP {A B C : Type} : PLens (A × C) (B × C) A B := sorry

-- #guard firstP.over String.length ("lens", true) == (4, true)
-- #endregion

/-! ### Van Laarhoven -/

-- #region lift_id
theorem lift_idL {S : Type} (F : Functor Type Type) (k : S → F.obj S) : (Lens.id S).lift F k = k := sorry
-- #endregion

-- #region log_functor
/-- A value together with a report. -/
def logF : Functor Type Type := sorry

/-- Changes the house number and reports the old one. Use `houseL.lift`. -/
def renumber (n : Nat) : Person → Person × String := sorry

-- #guard renumber 8 ada == (moveTo ada 8, "was 7")
-- #endregion

-- #region determined_by_two
/-- Two van Laarhoven lenses with the same `get` and `set` are the same function. -/
theorem agree {S A : Type} (v w : VL S A) (h : v.toLens = w.toLens) (F : Functor Type Type)
    (k : A → F.obj A) (s : S) : v.run F k s = w.run F k s := sorry
-- #endregion

end Cats.II.L9_1.Exercises
