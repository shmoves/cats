/-
Lecture II 4.2: EXERCISES. Replace every `sorry`. Solutions are in Solutions.lean.
-/
import Cats.II.L4_2.Defs
namespace Cats.II.L4_2.Exercises
open Cats Cats.II.L4_2

universe u
variable {C : Type u} [Category.{u, 0} C]

/-! ### The proof -/

-- #region contra
/-- Do not use the lemma for `Op C`. Follow the identity on `b` yourself. -/
theorem contra {b : C} {F : Functor (Op C) Type} (α : NatTrans (homTo b) F)
    {x : C} (h : x ⟶ b) :
    α.app ⟨x⟩ h = F.map (A := ⟨b⟩) (B := ⟨x⟩) h (α.app ⟨b⟩ (𝟙 b)) := by
  sorry
-- #endregion

-- #region oddBox
/-- No natural transformation has the odd box as its components. -/
theorem oddBox_not_natural :
    ¬ ∃ α : NatTrans (homFrom Bool) (Functor.id Type), ∀ (x : Type) (k : Bool → x),
      α.app x k = oddBox x k := by
  sorry
-- #endregion

/-! ### The lemma is natural -/

-- #region natural
/-- Change the functor: transform and then look at the identity, or look first. -/
theorem natural_in_F {a : C} {F G : Functor C Type} (β : NatTrans F G)
    (α : NatTrans (homFrom a) F) : phi (β.vcomp α) = β.app a (phi α) := by
  sorry

/-- An arrow `f : a ⟶ b` turns arrows out of `b` into arrows out of `a`. -/
def before {a b : C} (f : a ⟶ b) : NatTrans (homFrom b) (homFrom a) where
  app x := fun h : b ⟶ x => h ⊚ f
  naturality g := by funext h; exact (Category.assoc g h f).symm

/-- Change the object. -/
theorem natural_in_a {a b : C} {F : Functor C Type} (f : a ⟶ b)
    (α : NatTrans (homFrom a) F) : phi (α.vcomp (before f)) = F.map f (phi α) := by
  sorry
-- #endregion

/-! ### Universal elements -/

-- #region universal
/-- `q` is universal: every element at every `x` is `q`, moved by exactly one arrow. -/
def Universal {a : C} {F : Functor C Type} (q : F.obj a) : Prop :=
  ∀ (x : C) (t : F.obj x), ∃ f : a ⟶ x, F.map f q = t ∧ ∀ g : a ⟶ x, F.map g q = t → g = f

/-- If `α` has an inverse, then the element that belongs to it is universal. -/
theorem universal_of_iso {a : C} {F : Functor C Type} (α : NatTrans (homFrom a) F)
    (inv : (x : C) → F.obj x → (a ⟶ x))
    (left : ∀ (x : C) (h : a ⟶ x), inv x (α.app x h) = h)
    (right : ∀ (x : C) (t : F.obj x), α.app x (inv x t) = t) : Universal (phi α) := by
  sorry
-- #endregion

/-! ### Programs -/

-- #region handlers
/-- Write both conversions, so that `check` holds. -/
def toHandlers {A : Type} (m : Option A) : TwoHandlers A :=
  sorry
def fromHandlers {A : Type} (c : TwoHandlers A) : Option A :=
  sorry

theorem check {A : Type} (m : Option A) : fromHandlers (toHandlers m) = m := by
  sorry
-- #endregion

-- #region later
def start {A : Type} (xs : List A) : Later List A := fun _ k => xs.map k
def finish {A : Type} (b : Later List A) : List A := b A (fun a => a)

/-- Three maps, one traversal. -/
theorem one_traversal {A B D E : Type} (xs : List A) (f : A → B) (g : B → D) (h : D → E) :
    finish (((start xs).map f |>.map g).map h) = xs.map (fun a => h (g (f a))) := by
  sorry

theorem same_result {A B D E : Type} (xs : List A) (f : A → B) (g : B → D) (h : D → E) :
    finish (((start xs).map f |>.map g).map h) = ((xs.map f).map g).map h := by
  sorry
-- #endregion

/-! ### Co-Yoneda -/

-- #region cocompose
/-- Mapping over a pending value only adds to the pending arrow. -/
def Pending.map {F : Functor C Type} {a b : C} (g : a ⟶ b) (p : Pending F a) : Pending F b :=
  ⟨g ⊚ p.arrow, p.value⟩

theorem finish_map {F : Functor C Type} {a b : C} (g : a ⟶ b) (p : Pending F a) :
    (Pending.map g p).finish = F.map g p.finish := by
  sorry
-- #endregion

-- #region planned
/-- The pair is a functor for every `F : Type → Type 1`, without any `map` for `F`. -/
theorem planned_id {F : Type → Type 1} {A : Type} (p : Planned F A) :
    p.map (fun a => a) = p := by
  sorry

theorem planned_comp {F : Type → Type 1} {A B D : Type} (g : B → D) (f : A → B) (p : Planned F A) :
    p.map (fun a => g (f a)) = (p.map f).map g := by
  sorry
-- #endregion

end Cats.II.L4_2.Exercises
