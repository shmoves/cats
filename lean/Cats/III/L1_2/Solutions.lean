/-
Lecture III 1.2: SOLUTIONS. Try the exercises in `Exercises.lean` first.
-/
import Cats.III.L1_2.Defs
namespace Cats.III.L1_2.Solutions
open Cats Cats.I.L3_1 Cats.II.L3_1 Cats.III.L1_2

universe u₁ v₁ u₂ v₂

-- #region only_two
theorem only_two (α : NatTrans pairs (Functor.id Type)) : α = first ∨ α = second := by
  -- every value is decided by one value at Bool
  have key : ∀ (A : Type) (x y : A), α.app A (x, y) = cond (α.app Bool (false, true)) y x := by
    intro A x y
    have h := congrFun (α.naturality (A := Bool) (B := A) (fun b => cond b y x)) (false, true)
    exact h.symm
  cases h : α.app Bool (false, true) with
  | false => left; apply NatTrans.ext; intro A; funext ⟨x, y⟩; rw [key, h]; rfl
  | true => right; apply NatTrans.ext; intro A; funext ⟨x, y⟩; rw [key, h]; rfl
-- #endregion

-- #region ran_order
theorem ran_order {I A C : Type} {leA : A → A → Prop} {leC : C → C → Prop}
    (hA : IsPreorder leA) (hC : IsPreorder leC) {K : I → A} {D : I → C} {R : A → C}
    (hR : IsRanOrder leA leC K D R) (G : A → C) (mono : ∀ a a', leA a a' → leC (G a) (G a')) :
    (∀ i, leC (G (K i)) (D i)) ↔ ∀ a, leC (G a) (R a) := by
  constructor
  · intro h a
    exact (hR a).2 (G a) fun i ai => hC.trans (mono a (K i) ai) (h i)
  · intro h i
    exact hC.trans (h (K i)) ((hR (K i)).1 i (hA.refl (K i)))
-- #endregion

-- #region limit_is_ran
theorem limit_is_ran {J : Type u₁} [Category.{u₁, v₁} J] {C : Type u₂} [Category.{u₂, v₂} C]
    {D : Functor J C} {l : C} (π : Cone D l) (h : IsLimit π) :
    IsRan (forget J) D (Functor.const Pt l) π where
  factor {G} α := by
    -- `G` picks one object, and `α` is a cone with this object as apex
    let μ : Cone D (G.obj .it) :=
      { app := α.app
        naturality := fun f => (α.naturality f).trans (congrArg (α.app _ ⊚ ·) (G.map_id .it)) }
    obtain ⟨m, hm⟩ := h.factor μ
    refine ⟨⟨fun _ => m, fun _ => ?_⟩, NatTrans.ext fun j => ?_⟩
    · exact (Category.id_comp m).trans ((Category.comp_id m).symm.trans (congrArg (m ⊚ ·) (G.map_id .it).symm))
    · exact congrArg (fun ν : Cone D (G.obj .it) => ν.app j) hm
  unique {G} σ τ e := by
    apply NatTrans.ext
    intro p
    refine h.unique (σ.app .it) (τ.app .it) (NatTrans.ext fun j => ?_)
    exact congrArg (fun ν : NatTrans (G.comp (forget J)) D => ν.app j) e
-- #endregion

-- #region sum_by
theorem there_and_back {k d : Type} {G : Functor Type Type} (h : G.obj k → d) :
    specialise (generalise h) = h := by
  funext xs
  show h (G.map (𝟙 k) xs) = h xs
  rw [G.map_id]
  rfl

theorem back_and_there {k d : Type} {G : Functor Type Type} (α : NatTrans G (power k d)) :
    generalise (specialise α) = α := by
  apply NatTrans.ext
  intro A
  funext xs c
  exact (congrFun (congrFun (α.naturality (A := A) (B := k) c) xs) (fun x => x)).symm
-- #endregion

-- #region pullback_yes
theorem pullback_yes {A : Type} (χ : A → Bool) :
    IsPullback (Obj := Type) (P := { x // χ x = true }) χ yes Subtype.val (fun _ => ()) where
  square := funext fun x => x.2
  factor p' _ h := ⟨fun x => ⟨p' x, congrFun h x⟩, rfl, rfl⟩
  unique _ _ h _ := funext fun x => Subtype.ext (congrFun h x)
-- #endregion

-- #region hit_unique
theorem hit_unique {S A : Type} (m : S → A) (χ : A → Prop)
    (h : IsPullback (Obj := Type) χ holds m (fun _ => ())) : χ = hit m := by
  funext y
  apply propext
  constructor
  · intro hy
    -- the point `y`, as an arrow from the one-element type, factors through `m`
    obtain ⟨p, hp, _⟩ := h.factor (X := Unit) (fun _ => y) (fun _ => ()) (funext fun _ => eq_true hy)
    exact ⟨p (), congrFun hp ()⟩
  · rintro ⟨x, rfl⟩
    exact of_eq_true (congrFun h.square x)
-- #endregion

-- #region stage_round
theorem part_ask {X : Stages} (S : Part X) : S.ask.part = S := by
  apply Part.ext
  · funext x
    show (match since (S.today x) (S.tomorrow (X.step x)) with
      | .now => true | _ => false) = S.today x
    cases S.today x <;> cases S.tomorrow (X.step x) <;> rfl
  · rfl

theorem ask_part {X : Stages} (χ : StageMap X Omega) : χ.part.ask = χ := by
  apply StageMap.ext
  · funext x
    show since (match χ.now x with | .now => true | _ => false) (χ.later (X.step x)) = χ.now x
    rw [χ.square x]
    cases χ.now x <;> rfl
  · rfl
-- #endregion

-- #region enriched_reads
theorem enriched_yesNo {O : Type} (r : O → O → Bool) :
    (∃ E : Enriched yesNo O, E.hom = r) ↔ IsPreorder (fun a b => r a b = true) := by
  constructor
  · rintro ⟨E, rfl⟩
    refine ⟨fun a => E.id a rfl, fun {a b c} p q => E.comp a b c ?_⟩
    show (E.hom b c && E.hom a b) = true
    rw [p, q]; rfl
  · intro h
    refine ⟨⟨r, fun a _ => h.refl a, fun a b c e => ?_⟩, rfl⟩
    have e' : (r b c && r a b) = true := e
    rw [Bool.and_eq_true] at e'
    exact h.trans e'.2 e'.1

theorem enriched_minutes {O : Type} (E : Enriched minutes O) (a b c : O) :
    E.hom a a = 0 ∧ E.hom a c ≤ E.hom b c + E.hom a b :=
  ⟨Nat.le_zero.mp (E.id a), E.comp a b c⟩
-- #endregion

-- #region budget
theorem budget (z a b : Nat) : minutes.le (minutes.tensor z a) b ↔ minutes.le z (b - a) := by
  show b ≤ z + a ↔ b - a ≤ z
  omega

def selfEnriched : Enriched minutes Nat where
  hom a b := b - a
  id a := by show a - a ≤ 0; omega
  comp a b c := by show c - a ≤ (c - b) + (b - a); omega
-- #endregion

-- #region rel_adjoint
theorem total {A B : Type} {R : A → B → Prop} {S : B → A → Prop} (h : RelAdj R S) (a : A) :
    ∃ b, R a b := by
  obtain ⟨b, r, _⟩ := h.unit a a rfl
  exact ⟨b, r⟩

theorem single_valued {A B : Type} {R : A → B → Prop} {S : B → A → Prop} (h : RelAdj R S)
    {a : A} {b b' : B} (r : R a b) (r' : R a b') : b = b' := by
  obtain ⟨b₀, _, s⟩ := h.unit a a rfl
  have e : b₀ = b := h.counit b₀ b ⟨a, s, r⟩
  have e' : b₀ = b' := h.counit b₀ b' ⟨a, s, r'⟩
  exact e.symm.trans e'

theorem graph_adjoint {A B : Type} (f : A → B) :
    RelAdj (fun a b => f a = b) (fun b a => f a = b) where
  unit a a' e := ⟨f a, rfl, by rw [e]⟩
  counit _ _ := by rintro ⟨a, p, q⟩; exact p.symm.trans q
-- #endregion

end Cats.III.L1_2.Solutions
