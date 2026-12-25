/-
Lecture II 4.2: SOLUTIONS.
-/
import Cats.II.L4_2.Defs
namespace Cats.II.L4_2.Solutions
open Cats Cats.II.L4_2

universe u
variable {C : Type u} [Category.{u, 0} C]

/-! ### The proof -/

-- #region contra
/-- Do not use the lemma for `Op C`. Follow the identity on `b` yourself. -/
theorem contra {b : C} {F : Functor (Op C) Type} (α : NatTrans (homTo b) F)
    {x : C} (h : x ⟶ b) :
    α.app ⟨x⟩ h = F.map (A := ⟨b⟩) (B := ⟨x⟩) h (α.app ⟨b⟩ (𝟙 b)) := by
  calc α.app ⟨x⟩ h
    _ = α.app ⟨x⟩ (𝟙 b ⊚ h) := congrArg (α.app ⟨x⟩) (Category.id_comp h).symm
    _ = F.map (A := ⟨b⟩) (B := ⟨x⟩) h (α.app ⟨b⟩ (𝟙 b)) :=
        (congrFun (α.naturality (A := ⟨b⟩) (B := ⟨x⟩) h) (𝟙 b)).symm
-- #endregion

-- #region oddBox
/-- No natural transformation has the odd box as its components. -/
theorem oddBox_not_natural :
    ¬ ∃ α : NatTrans (homFrom Bool) (Functor.id Type), ∀ (x : Type) (k : Bool → x),
      α.app x k = oddBox x k := by
  intro ⟨α, same⟩
  -- the square of `Bool.toNat`, starting with the identity
  have sq : Bool.toNat (α.app Bool (fun b => b)) = α.app Nat Bool.toNat :=
    congrFun (α.naturality (A := Bool) (B := Nat) Bool.toNat) (fun b => b)
  rw [same, same, oddBox_at_id, oddBox_at_toNat] at sq
  contradiction   -- `sq` says 1 = 0
-- #endregion

/-! ### The lemma is natural -/

-- #region natural
/-- Change the functor: transform and then look at the identity, or look first. -/
theorem natural_in_F {a : C} {F G : Functor C Type} (β : NatTrans F G)
    (α : NatTrans (homFrom a) F) : phi (β.vcomp α) = β.app a (phi α) := by
  rfl

/-- An arrow `f : a ⟶ b` turns arrows out of `b` into arrows out of `a`. -/
def before {a b : C} (f : a ⟶ b) : NatTrans (homFrom b) (homFrom a) where
  app x := fun h : b ⟶ x => h ⊚ f
  naturality g := by funext h; exact (Category.assoc g h f).symm

/-- Change the object. -/
theorem natural_in_a {a b : C} {F : Functor C Type} (f : a ⟶ b)
    (α : NatTrans (homFrom a) F) : phi (α.vcomp (before f)) = F.map f (phi α) := by
  calc α.app b (𝟙 b ⊚ f)
    _ = α.app b f                  := congrArg (α.app b) (Category.id_comp f)
    _ = (psi (phi α)).app b f      := by rw [psi_phi]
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
  intro x t
  -- `α.app x h` is `F.map h` of the element, by the lemma
  have value : ∀ h : a ⟶ x, F.map h (phi α) = α.app x h := fun h =>
    congrFun (congrArg (fun β : NatTrans (homFrom a) F => β.app x) (psi_phi α)) h
  refine ⟨inv x t, ?_, ?_⟩
  · rw [value, right]
  · intro g hg
    rw [value] at hg
    rw [← hg, left]
-- #endregion

/-! ### Programs -/

-- #region handlers
/-- Write both conversions, so that `check` holds. -/
def toHandlers {A : Type} (m : Option A) : TwoHandlers A :=
  fun _ onNone onSome => match m with
    | none => onNone
    | some a => onSome a
def fromHandlers {A : Type} (c : TwoHandlers A) : Option A :=
  c (Option A) none some

theorem check {A : Type} (m : Option A) : fromHandlers (toHandlers m) = m := by
  cases m <;> rfl
-- #endregion

-- #region later
def start {A : Type} (xs : List A) : Later List A := fun _ k => xs.map k
def finish {A : Type} (b : Later List A) : List A := b A (fun a => a)

/-- Three maps, one traversal. -/
theorem one_traversal {A B D E : Type} (xs : List A) (f : A → B) (g : B → D) (h : D → E) :
    finish (((start xs).map f |>.map g).map h) = xs.map (fun a => h (g (f a))) := by
  rfl

theorem same_result {A B D E : Type} (xs : List A) (f : A → B) (g : B → D) (h : D → E) :
    finish (((start xs).map f |>.map g).map h) = ((xs.map f).map g).map h := by
  rw [one_traversal, List.map_map, List.map_map]
  rfl
-- #endregion

/-! ### Co-Yoneda -/

-- #region cocompose
/-- Mapping over a pending value only adds to the pending arrow. -/
def Pending.map {F : Functor C Type} {a b : C} (g : a ⟶ b) (p : Pending F a) : Pending F b :=
  ⟨g ⊚ p.arrow, p.value⟩

theorem finish_map {F : Functor C Type} {a b : C} (g : a ⟶ b) (p : Pending F a) :
    (Pending.map g p).finish = F.map g p.finish := by
  exact congrFun (F.map_comp g p.arrow) p.value
-- #endregion

-- #region planned
/-- The pair is a functor for every `F : Type → Type 1`, without any `map` for `F`. -/
theorem planned_id {F : Type → Type 1} {A : Type} (p : Planned F A) :
    p.map (fun a => a) = p := by
  rfl

theorem planned_comp {F : Type → Type 1} {A B D : Type} (g : B → D) (f : A → B) (p : Planned F A) :
    p.map (fun a => g (f a)) = (p.map f).map g := by
  rfl
-- #endregion

end Cats.II.L4_2.Solutions
