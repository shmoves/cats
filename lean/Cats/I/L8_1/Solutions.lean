/-
Lecture 8.1: SOLUTIONS.
-/
import Cats.I.L8_1.Defs
namespace Cats.I.L8_1.Solutions
open Cats Cats.I.L2_1 Cats.I.L8_1

universe u v

/-! ### Function objects -/

-- #region functions_isFunctionObject
theorem functions_isFunctionObject (A B : Type) : IsFunctionObject (functions A B) := by
  constructor
  · intro c'                                    -- existence
    exact ⟨fun z => fun a => c'.act (z, a), rfl⟩
  · intro c' h k hh hk                          -- uniqueness
    funext z a
    -- at (z, a), both triangles compute the same value
    exact congrFun (hh.trans hk.symm) (z, a)
-- #endregion

-- #region tables_isFunctionObject
theorem tables_isFunctionObject (B : Type) : IsFunctionObject (tables B) := by
  constructor
  · intro c'
    refine ⟨fun z => (c'.act (z, true), c'.act (z, false)), ?_⟩
    funext (z, a)
    cases a <;> rfl                             -- one check for each input
  · intro c' h k hh hk
    have e := hh.trans hk.symm
    funext z
    exact Prod.ext (congrFun e (z, true)) (congrFun e (z, false))
-- #endregion

section
variable {Obj : Type u} [Category.{u, v} Obj] [HasProducts Obj]

-- #region self_factor
theorem self_factor {A B : Obj} {c : Candidate A B} (hc : IsFunctionObject c)
    (k : c.obj ⟶ c.obj) (hk : Factorises c c k) : k = 𝟙 c.obj := by
  apply hc.2 c k (𝟙 c.obj) hk
  -- the identity explains `c` by itself as well
  show c.act ⊚ cross (𝟙 c.obj) (𝟙 A) = c.act
  rw [cross_id, Category.comp_id]
-- #endregion

/-- Two explanations in a row give an explanation. -/
theorem Factorises.comp {A B : Obj} {c d e : Candidate A B} {h : d.obj ⟶ e.obj}
    {k : c.obj ⟶ d.obj} (hh : Factorises d e h) (hk : Factorises c d k) :
    Factorises c e (h ⊚ k) := by
  show e.act ⊚ cross (h ⊚ k) (𝟙 A) = c.act
  rw [← cross_comp, ← Category.assoc, hh, hk]

-- #region function_object_unique
theorem function_object_unique {A B : Obj} {c d : Candidate A B}
    (hc : IsFunctionObject c) (hd : IsFunctionObject d) :
    ∃ h : c.obj ⟶ d.obj, Factorises c d h ∧ IsIso h := by
  obtain ⟨h, hh⟩ := hd.1 c
  obtain ⟨k, hk⟩ := hc.1 d
  refine ⟨h, hh, k, ?_, ?_⟩
  · apply self_factor hc
    show c.act ⊚ cross (k ⊚ h) (𝟙 A) = c.act
    rw [← cross_comp, ← Category.assoc, hk, hh]
  · apply self_factor hd
    show d.act ⊚ cross (h ⊚ k) (𝟙 A) = d.act
    rw [← cross_comp, ← Category.assoc, hh, hk]
-- #endregion
end

/-! ### Currying -/

-- #region round_trips
theorem uncurry_curry {A B C : Type} (f : A × B → C) : uncurry (curry f) = f := by
  funext (a, b)
  rfl

theorem curry_uncurry {A B C : Type} (f : A → (B → C)) : curry (uncurry f) = f := by
  funext a b
  rfl
-- #endregion

-- #region flip
def flip {A B C : Type} (f : A → (B → C)) : B → (A → C) :=
  fun b => fun a => f a b
-- #endregion

section
variable {Obj : Type u} [Category.{u, v} Obj] [CartesianClosed Obj]

-- #region lam_fusion
theorem lam_fusion {Z Y A B : Obj} (g : Z ⨯ A ⟶ B) (k : Y ⟶ Z) :
    lam g ⊚ k = lam (g ⊚ cross k (𝟙 A)) := by
  apply lam_unique
  rw [eval_lam, ← cross_comp, ← Category.assoc, eval_lam]
-- #endregion

-- #region post
def post (A : Obj) {B C : Obj} (g : B ⟶ C) : exp A B ⟶ exp A C :=
  lam (g ⊚ eval)

/-- In the category of types, this is composition. -/
example {A B C : Type} (g : B → C) (f : A → B) : post (Obj := Type) A g f = g ∘ f := rfl
-- #endregion

/-! ### Names -/

-- #region names
def unname {A B : Obj} (n : one ⟶ exp A B) : A ⟶ B :=
  eval ⊚ pair (n ⊚ toOne A) (𝟙 A)

def name {A B : Obj} (f : A ⟶ B) : one ⟶ exp A B :=
  lam (f ⊚ snd)

theorem unname_name {A B : Obj} (f : A ⟶ B) : unname (name f) = f := by
  have split : pair (name f ⊚ toOne A) (𝟙 A)
      = cross (name f) (𝟙 A) ⊚ pair (toOne A) (𝟙 A) := by
    rw [cross_pair, Category.id_comp]
  calc unname (name f)
      = eval ⊚ (cross (name f) (𝟙 A) ⊚ pair (toOne A) (𝟙 A)) := by rw [unname, split]
    _ = (f ⊚ snd) ⊚ pair (toOne A) (𝟙 A) := by rw [← Category.assoc, name, eval_lam]
    _ = f ⊚ 𝟙 A := by rw [Category.assoc, snd_pair]
    _ = f := Category.comp_id f
-- #endregion

-- #region name_unname
theorem name_unname {A B : Obj} (n : one ⟶ exp A B) : name (unname n) = n := by
  apply lam_unique
  have e : pair (n ⊚ toOne A) (𝟙 A) ⊚ snd = cross n (𝟙 A) := by
    apply pair_unique
    · rw [← Category.assoc, fst_pair, cross, fst_pair, Category.assoc,
        toOne_unique (toOne A ⊚ snd) fst]
    · rw [← Category.assoc, snd_pair, cross, snd_pair]
  rw [name, eval_lam, unname, Category.assoc, e]
-- #endregion

-- #region zero_object
theorem zero_object (init : ∀ {X : Obj} (f g : (one : Obj) ⟶ X), f = g)
    {A B : Obj} (f g : A ⟶ B) : f = g := by
  rw [← unname_name f, ← unname_name g, init (name f) (name g)]
-- #endregion
end

/-! ### Powers -/

-- #region powers
theorem power_zero (A : Type) : ∃ f : Empty → A, ∀ g : Empty → A, g = f :=
  ⟨fun x => x.elim, fun g => by funext x; exact x.elim⟩

theorem one_power (A : Type) : ∃ f : A → Unit, ∀ g : A → Unit, g = f :=
  ⟨fun _ => (), fun g => by funext x; rfl⟩

theorem power_one (A : Type) :
    IsIso (Obj := Type) (A := Unit → A) (B := A) (fun f => f ()) :=
  ⟨fun a => fun _ => a, rfl, rfl⟩
-- #endregion

end Cats.I.L8_1.Solutions
