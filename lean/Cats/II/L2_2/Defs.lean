/-
Lecture II 2.2: Limits, Naturality. Definitions used by the exercises.
-/
import Cats.Hom
import Cats.Limits
import Cats.I.L2_1.Defs
import Cats.II.L1_2.Defs
import Cats.II.L2_1.Defs
namespace Cats.II.L2_2
open Cats Cats.I.L2_1 Cats.II.L1_2 Cats.II.L2_1

universe u v

/-! ## The family of functions between the two functors

The functors themselves are `homTo l` (`Cats/Hom.lean`) and `cones D` (Lecture II 2.1). -/

section
variable {J : Type} [Category.{0, v} J] {C : Type u} [Category.{u, 0} C]

-- #region element
/-- The square, followed with one element `u`: compose with `f` before or after making the cone. -/
theorem square_at {D : Functor J C} {l c c' : C} (π : Cone D l) (u : c ⟶ l) (f : c' ⟶ c) :
    π.precomp (u ⊚ f) = (π.precomp u).precomp f := by
  apply NatTrans.ext
  intro i                                        -- one component at a time
  exact (Category.assoc (leg π i) u f).symm      -- π_i ⊚ (u ⊚ f) = (π_i ⊚ u) ⊚ f
-- #endregion

-- #region hom-to-cones
/-- Any cone `π` with apex `l` gives a natural transformation. It need not be a limit cone. -/
def homToCones {D : Functor J C} {l : C} (π : Cone D l) : NatTrans (homTo l) (cones D) where
  app c := fun u => toCone π c.unop u
  naturality f := by
    funext u
    exact (square_at π u f).symm
-- #endregion

-- #region natural-form
/-- Every natural family is of this kind: it is "compose with one fixed cone".
The cone is what the component at `l` makes of the identity. -/
theorem natural_form {D : Functor J C} {l : C} (α : NatTrans (homTo l) (cones D))
    {c : C} (u : c ⟶ l) :
    α.app ⟨c⟩ u = Cone.precomp (α.app ⟨l⟩ (𝟙 l)) u := by
  -- the square of `u`, started with the identity
  have sq : Cone.precomp (α.app ⟨l⟩ (𝟙 l)) u = α.app ⟨c⟩ (𝟙 l ⊚ u) :=
    congrFun (α.naturality (A := ⟨l⟩) (B := ⟨c⟩) u) (𝟙 l)
  rw [Category.id_comp] at sq
  exact sq.symm
-- #endregion

-- #region jointly-mono
/-- Together, the arrows of `π` tell any two arrows into `l` apart. -/
def JointlyMono {D : Functor J C} {l : C} (π : Cone D l) : Prop :=
  ∀ (c : C) (m₁ m₂ : c ⟶ l), (∀ i, leg π i ⊚ m₁ = leg π i ⊚ m₂) → m₁ = m₂
-- #endregion

end

/-! ## The same square for types: arrays -/

-- #region in-type
/-- For functions, both ways compute to the same thing, so `rfl` proves the square.
`u` is a table of pairs; `f` looks up a row. Left: look up, then split. Right: split, then look up. -/
theorem split_lookup {A B c c' : Type} (u : c → A × B) (f : c' → c) :
    ((fun y => (u (f y)).1), (fun y => (u (f y)).2))
      = ((fun x => (u x).1) ∘ f, (fun x => (u x).2) ∘ f) := rfl
-- #endregion

/-! ## The empty index category, and pairs of arrows -/

-- #region discrete-empty
/-- No objects, so nothing has to be said. -/
instance : Category Empty where
  Hom a _ := a.elim
  id a := a.elim
  comp {a} _ _ := a.elim
  id_comp {a} _ := a.elim
  comp_id {a} _ := a.elim
  assoc {a} _ _ _ := a.elim
-- #endregion

section
variable {C : Type u} [Category.{u, 0} C]

-- #region pairs-into
/-- `c ↦` the pairs of an arrow `c ⟶ A` and an arrow `c ⟶ B`. -/
def pairsInto (A B : C) : Functor (Op C) Type where
  obj c := (c.unop ⟶ A) × (c.unop ⟶ B)
  map {x y} f := fun (h : (x.unop ⟶ A) × (x.unop ⟶ B)) =>
    (Category.comp (Obj := C) h.1 f, Category.comp (Obj := C) h.2 f)
  map_id x := by
    funext h
    exact Prod.ext (Category.comp_id (Obj := C) h.1) (Category.comp_id (Obj := C) h.2)
  map_comp g f := by
    funext h
    exact Prod.ext (Category.assoc (Obj := C) h.1 f g).symm (Category.assoc (Obj := C) h.2 f g).symm
-- #endregion

-- #region empty-diagram
/-- The only functor from the empty category. -/
def emptyDiagram (C : Type u) [Category.{u, 0} C] : Functor Empty C where
  obj a := a.elim
  map {a} _ := a.elim
  map_id a := a.elim
  map_comp {a} _ _ := a.elim

/-- The only cone with apex `c`: an apex and nothing else. -/
def emptyCone (c : C) : Cone (emptyDiagram C) c where
  app a := a.elim
  naturality {a} _ := a.elim
-- #endregion

end

/-! ## A bijection that is not natural: numbers under addition, as a category with one object -/

-- #region add-nat
/-- One object. Its arrows are the natural numbers, and composition is addition. -/
inductive Dot where
  | dot

instance : Category Dot where
  Hom _ _ := Nat
  id _ := (0 : Nat)
  comp g f := Nat.add g f
  id_comp f := Nat.zero_add f
  comp_id f := Nat.add_zero f
  assoc h g f := Nat.add_assoc h g f
-- #endregion

-- #region pairing
/-- `0 + 1 + ... + n` -/
def tri : Nat → Nat
  | 0     => 0
  | n + 1 => tri n + (n + 1)

/-- Cantor's numbering of pairs, diagonal by diagonal. -/
def number (a b : Nat) : Nat := tri (a + b) + b
-- #endregion

-- #region pairing-bijective
theorem tri_mono (m k : Nat) : tri m ≤ tri (m + k) := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih => exact Nat.le_trans ih (Nat.le_add_right _ _)

/-- No number is used twice. -/
theorem number_injective (a b a' b' : Nat) (h : number a b = number a' b') : a = a' ∧ b = b' := by
  unfold number at h
  -- a pair on an earlier diagonal has a smaller number
  have before : ∀ s t, s < t → tri s + s < tri t := by
    intro s t hst
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hst
    have h₁ := tri_mono (s + 1) k
    have h₂ : tri (s + 1) = tri s + (s + 1) := rfl
    have h₃ : s + k + 1 = s + 1 + k := by omega
    rw [h₃]; omega
  rcases Nat.lt_trichotomy (a + b) (a' + b') with hlt | heq | hgt
  · have := before _ _ hlt; omega
  · rw [heq] at h; omega
  · have := before _ _ hgt; omega

/-- Every number is used. -/
theorem number_surjective (n : Nat) : ∃ a b, number a b = n := by
  induction n with
  | zero => exact ⟨0, 0, rfl⟩
  | succ n ih =>
    obtain ⟨a, b, h⟩ := ih
    cases a with
    | zero =>                                     -- end of a diagonal: start the next one
      refine ⟨b + 1, 0, ?_⟩
      have h₂ : tri (b + 1) = tri b + (b + 1) := rfl
      simp only [number, Nat.zero_add, Nat.add_zero] at h ⊢
      omega
    | succ a =>                                   -- next pair on the same diagonal
      refine ⟨a, b + 1, ?_⟩
      have h₃ : a + (b + 1) = a + 1 + b := by omega
      simp only [number] at h ⊢
      rw [h₃]; omega
-- #endregion

-- #region no-product
/-- And still, no cone over the pair (•, •) is a limit. -/
theorem no_product (π : Cone (choose Dot.dot Dot.dot) Dot.dot) : ¬ IsLimit π := by
  intro h
  obtain ⟨m, hm⟩ := h.factor (candidate (a := Dot.dot) (b := Dot.dot) (c := .dot) (0 : Nat) (1 : Nat))
  obtain ⟨n, hn⟩ := h.factor (candidate (a := Dot.dot) (b := Dot.dot) (c := .dot) (1 : Nat) (0 : Nat))
  let p : Nat := leg π .one
  let q : Nat := leg π .two
  let m' : Nat := m
  let n' : Nat := n
  have h₁ : p + m' = 0 := congrArg (fun μ => NatTrans.app μ Pts.one) hm
  have h₂ : q + m' = 1 := congrArg (fun μ => NatTrans.app μ Pts.two) hm
  have h₃ : p + n' = 1 := congrArg (fun μ => NatTrans.app μ Pts.one) hn
  have h₄ : q + n' = 0 := congrArg (fun μ => NatTrans.app μ Pts.two) hn
  omega
-- #endregion

end Cats.II.L2_2
