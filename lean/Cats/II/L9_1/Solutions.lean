/-
Lecture II 9.1: SOLUTIONS.
-/
import Cats.II.L9_1.Defs
namespace Cats.II.L9_1.Solutions
open Cats Cats.II.L9_1

/-! ### Building lenses -/

-- #region build
def townL : Lens Address String where
  get a   := a.city
  set a c := { a with city := c }

def homeTownL : Lens Person String := addressL ⋙ townL

#guard homeTownL.get ada == "Graz"
#guard (homeTownL.set ada "Linz").address.city == "Linz"
#guard (homeTownL.set ada "Linz").address.street.number == 7
-- #endregion

/-! ### The laws -/

-- #region set_same_twice
/-- Writing the same value twice is writing it once. PutPut is not needed for this. -/
theorem set_same_twice {S A : Type} (l : Lens S A) (gp : l.GetPut) (pg : l.PutGet) (s : S) (a : A) :
    l.set (l.set s a) a = l.set s a :=
  calc l.set (l.set s a) a
    _ = l.set (l.set s a) (l.get (l.set s a)) := by rw [pg s a]
    _ = l.set s a                             := gp (l.set s a)
-- #endregion

-- #region set_determines_get
/-- `get s` is the only value whose writing leaves `s` alone. -/
theorem set_fixes_iff {S A : Type} (l : Lens S A) (gp : l.GetPut) (pg : l.PutGet) (s : S) (a : A) :
    l.set s a = s ↔ a = l.get s := by
  constructor
  · intro h
    calc a
      _ = l.get (l.set s a) := (pg s a).symm
      _ = l.get s           := by rw [h]
  · intro h
    rw [h]
    exact gp s

theorem set_determines_get {S A : Type} (l m : Lens S A) (gp : l.GetPut)
    (gp' : m.GetPut) (pg' : m.PutGet) (h : l.set = m.set) : l.get = m.get := by
  funext s
  apply (set_fixes_iff m gp' pg' s (l.get s)).mp
  rw [← h]
  exact gp s
-- #endregion

/-! ### Focus and rest -/

-- #region way_back
/-- From the fibre over `a` to the fibre over `b`, and back. -/
theorem way_back {S A : Type} (l : Lens S A) (h : l.Lawful) (s : S) (b : A) :
    l.set (l.set s b) (l.get s) = s :=
  calc l.set (l.set s b) (l.get s)
    _ = l.set s (l.get s) := h.putPut s b (l.get s)
    _ = s                 := h.getPut s
-- #endregion

-- #region no_length_lens
theorem no_length_lens : ¬ ∃ l : Lens (List Bool) Nat, l.Lawful ∧ l.get = List.length := by
  intro ⟨l, h, hget⟩
  -- a list of length 0 is empty
  have empty : ∀ xs, l.set xs 0 = [] := by
    intro xs
    have : (l.set xs 0).length = 0 := by rw [← hget]; exact h.putGet xs 0
    exact List.eq_nil_of_length_eq_zero this
  have one : ∀ b, l.get [b] = 1 := by intro b; rw [hget]; rfl
  have back : ∀ b, l.set [] 1 = [b] := by
    intro b
    calc l.set [] 1
      _ = l.set (l.set [b] 0) 1       := by rw [empty]
      _ = l.set [b] 1                 := h.putPut [b] 0 1
      _ = l.set [b] (l.get [b])       := by rw [one]
      _ = [b]                         := h.getPut [b]
  have : [true] = [false] := (back true).symm.trans (back false)
  exact absurd this (by decide)
-- #endregion

-- #region rest_at
/-- With a fixed `a₀`, the wholes that show `a₀` can serve as the rests. -/
def apartAt {S A : Type} (l : Lens S A) (h : l.Lawful) (a₀ : A) (s : S) : A × { c : S // l.get c = a₀ } :=
  (l.get s, ⟨l.set s a₀, h.putGet s a₀⟩)

def togetherAt {S A : Type} (l : Lens S A) (a₀ : A) (p : A × { c : S // l.get c = a₀ }) : S :=
  l.set p.2.1 p.1

theorem togetherAt_apartAt {S A : Type} (l : Lens S A) (h : l.Lawful) (a₀ : A) (s : S) :
    togetherAt l a₀ (apartAt l h a₀ s) = s :=
  way_back l h s a₀

theorem apartAt_togetherAt {S A : Type} (l : Lens S A) (h : l.Lawful) (a₀ : A)
    (p : A × { c : S // l.get c = a₀ }) : apartAt l h a₀ (togetherAt l a₀ p) = p := by
  obtain ⟨a, c, hc⟩ := p
  apply Prod.ext
  · exact h.putGet c a
  · apply Subtype.ext
    calc l.set (l.set c a) a₀
      _ = l.set c a₀        := h.putPut c a a₀
      _ = l.set c (l.get c) := by rw [hc]
      _ = c                 := h.getPut c
-- #endregion

-- #region iso_lens
/-- An isomorphism is a lens whose `set` forgets the old whole. -/
def isoLens {S A : Type} (f : S → A) (g : A → S) : Lens S A where
  get     := f
  set _ a := g a

theorem isoLens_lawful {S A : Type} (f : S → A) (g : A → S) (h₁ : ∀ s, g (f s) = s)
    (h₂ : ∀ a, f (g a) = a) : (isoLens f g).Lawful :=
  ⟨h₁, fun _ a => h₂ a, fun _ _ _ => rfl⟩

/-- Conversely: if `get` merges nothing, then `set` cannot depend on the old whole. -/
theorem set_forgets {S A : Type} (l : Lens S A) (h : l.Lawful) (inj : ∀ s t, l.get s = l.get t → s = t)
    (s t : S) (a : A) : l.set s a = l.set t a := by
  apply inj
  rw [h.putGet, h.putGet]
-- #endregion

/-! ### Composition -/

-- #region sloppy_laws
theorem sloppy_putGet {S A B : Type} (a₀ : A) (l : Lens S A) (m : Lens A B) (hl : l.PutGet) (hm : m.PutGet) :
    (sloppy a₀ l m).PutGet := by
  intro s b
  calc m.get (l.get (l.set s (m.set a₀ b)))
    _ = m.get (m.set a₀ b) := by rw [hl]
    _ = b                  := hm a₀ b

theorem sloppy_putPut {S A B : Type} (a₀ : A) (l : Lens S A) (m : Lens A B) (hl : l.PutPut) :
    (sloppy a₀ l m).PutPut :=
  fun s b c => hl s (m.set a₀ b) (m.set a₀ c)
-- #endregion

-- #region over_laws
theorem over_id {S A : Type} (l : Lens S A) (h : l.GetPut) : l.over (fun a => a) = fun s => s := by
  funext s
  exact h s

theorem over_comp {S A : Type} (l : Lens S A) (h : l.Lawful) (g f : A → A) :
    l.over (g ∘ f) = l.over g ∘ l.over f := by
  funext s
  show l.set s (g (f (l.get s))) = l.set (l.set s (f (l.get s))) (g (l.get (l.set s (f (l.get s)))))
  rw [h.putGet, h.putPut]
-- #endregion

-- #region unit_terminal
/-- There is exactly one lawful lens into `Unit`. -/
def nothingL (S : Type) : Lens S Unit := ⟨fun _ => (), fun s _ => s⟩

theorem nothingL_lawful (S : Type) : (nothingL S).Lawful := ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem nothingL_unique {S : Type} (l : Lens S Unit) (h : l.Lawful) : l = nothingL S := by
  obtain ⟨get, set⟩ := l
  have hset : set = fun s _ => s := by
    funext s u
    exact h.getPut s
  rw [hset]
  rfl
-- #endregion

/-! ### Changing types -/

-- #region first_p
def firstP {A B C : Type} : PLens (A × C) (B × C) A B where
  get p   := p.1
  set p b := (b, p.2)

#guard firstP.over String.length ("lens", true) == (4, true)

/-- Each law, at the types where it makes sense. -/
example {A C : Type} (p : A × C) : firstP.set p (firstP.get p (B := A)) = p := rfl
example {A B C : Type} (p : A × C) (b : B) : (firstP.get (firstP.set p b) (B := A) : B) = b := rfl
example {A B B' C : Type} (p : A × C) (b : B) (b' : B') :
    firstP.set (firstP.set p b) b' = firstP.set p b' := rfl
-- #endregion

/-! ### Van Laarhoven -/

-- #region lift_id
theorem lift_idL {S : Type} (F : Functor Type Type) (k : S → F.obj S) : (Lens.id S).lift F k = k := by
  funext s
  exact congrFun (F.map_id S) (k s)
-- #endregion

-- #region log_functor
/-- A value together with a report. -/
def logF : Functor Type Type where
  obj X := X × String
  map f := fun p => (f p.1, p.2)
  map_id _ := rfl
  map_comp _ _ := rfl

def renumber (n : Nat) : Person → Person × String :=
  houseL.lift logF (fun old => (n, "was " ++ toString old))

#guard renumber 8 ada == (moveTo ada 8, "was 7")
-- #endregion

-- #region determined_by_two
/-- Two van Laarhoven lenses with the same `get` and `set` are the same function. -/
theorem agree {S A : Type} (v w : VL S A) (h : v.toLens = w.toLens) (F : Functor Type Type)
    (k : A → F.obj A) (s : S) : v.run F k s = w.run F k s := by
  rw [← run_toLens v, ← run_toLens w, h]
-- #endregion

end Cats.II.L9_1.Solutions
