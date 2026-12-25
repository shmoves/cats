/-
Lecture II 3.1: Examples of limits and colimits. Definitions used by the exercises.
-/
import Cats.Hom
import Cats.Limits
import Cats.I.L2_1.Defs
namespace Cats.II.L3_1
open Cats Cats.I.L2_1

universe u v u₁ v₁ u₂ v₂ u₃ v₃

/-! ## Two shapes -/

-- #region par-shape
/-- The shape of the equaliser: two objects and two parallel arrows (and the identities). -/
inductive Par | one | two

inductive ParHom : Par → Par → Type
  | id (i : Par) : ParHom i i
  | f : ParHom .one .two
  | g : ParHom .one .two
-- #endregion

/-- Nothing composes except with an identity. -/
def ParHom.comp : {a b c : Par} → ParHom b c → ParHom a b → ParHom a c
  | _, _, _, .id _, k => k
  | _, _, _, .f, .id _ => .f
  | _, _, _, .g, .id _ => .g

instance : Category Par where
  Hom := ParHom
  id := ParHom.id
  comp := ParHom.comp
  id_comp k := by cases k <;> rfl
  comp_id k := by cases k <;> rfl
  assoc c b a := by cases c <;> cases b <;> cases a <;> rfl

-- #region cospan-shape
/-- The shape of the pullback: three objects and two arrows with a common end. -/
inductive Cospan | one | two | three

inductive CospanHom : Cospan → Cospan → Type
  | id (i : Cospan) : CospanHom i i
  | f : CospanHom .one .three
  | g : CospanHom .two .three
-- #endregion

/-- Nothing composes except with an identity. -/
def CospanHom.comp : {a b c : Cospan} → CospanHom b c → CospanHom a b → CospanHom a c
  | _, _, _, .id _, k => k
  | _, _, _, .f, .id _ => .f
  | _, _, _, .g, .id _ => .g

instance : Category Cospan where
  Hom := CospanHom
  id := CospanHom.id
  comp := CospanHom.comp
  id_comp k := by cases k <;> rfl
  comp_id k := by cases k <;> rfl
  assoc c b a := by cases c <;> cases b <;> cases a <;> rfl

section
variable {Obj : Type u} [Category.{u, v} Obj]

/-! ## Equaliser and pullback, in any category -/

-- #region equaliser
/-- `e` is an equaliser of `f` and `g`. -/
structure IsEqualiser {A B E : Obj} (f g : A ⟶ B) (e : E ⟶ A) : Prop where
  /-- It is a cone... -/
  agree : f ⊚ e = g ⊚ e
  /-- ...every cone factors through it... -/
  factor : ∀ {X : Obj} (p : X ⟶ A), f ⊚ p = g ⊚ p → ∃ m : X ⟶ E, e ⊚ m = p
  /-- ...in at most one way. -/
  unique : ∀ {X : Obj} (m n : X ⟶ E), e ⊚ m = e ⊚ n → m = n
-- #endregion

-- #region pullback
/-- `P` with `p` and `q` is a pullback of `f` and `g`. -/
structure IsPullback {A B C P : Obj} (f : A ⟶ C) (g : B ⟶ C) (p : P ⟶ A) (q : P ⟶ B) : Prop where
  square : f ⊚ p = g ⊚ q
  factor : ∀ {X : Obj} (p' : X ⟶ A) (q' : X ⟶ B), f ⊚ p' = g ⊚ q' →
    ∃ m : X ⟶ P, p ⊚ m = p' ∧ q ⊚ m = q'
  unique : ∀ {X : Obj} (m n : X ⟶ P), p ⊚ m = p ⊚ n → q ⊚ m = q ⊚ n → m = n
-- #endregion

-- #region product
/-- The product, as in Lecture I 4.2: the same without a square. -/
structure IsProduct {A B P : Obj} (p : P ⟶ A) (q : P ⟶ B) : Prop where
  factor : ∀ {X : Obj} (p' : X ⟶ A) (q' : X ⟶ B), ∃ m : X ⟶ P, p ⊚ m = p' ∧ q ⊚ m = q'
  unique : ∀ {X : Obj} (m n : X ⟶ P), p ⊚ m = p ⊚ n → q ⊚ m = q ⊚ n → m = n

/-- `T` is terminal: there is an arrow from every object, and never two different ones. -/
structure IsTerminal (T : Obj) : Prop where
  arrow : ∀ X : Obj, Nonempty (X ⟶ T)
  unique : ∀ {X : Obj} (f g : X ⟶ T), f = g
-- #endregion

/-! ## They are limits in the sense of Lecture 1.2 -/

-- #region par-diagram
/-- A diagram of this shape is a choice of two parallel arrows. -/
def parallel {A B : Obj} (f g : A ⟶ B) : Functor Par Obj where
  obj | .one => A | .two => B
  map k := match k with
    | ParHom.id _ => 𝟙 _
    | ParHom.f => f
    | ParHom.g => g
  map_id _ := rfl
  map_comp b a := by
    cases b <;> cases a <;> first | exact (Category.id_comp _).symm | exact (Category.comp_id _).symm

/-- One arrow `p` with `f ⊚ p = g ⊚ p` gives a whole cone. The second projection is `f ⊚ p`. -/
def forkCone {A B X : Obj} {f g : A ⟶ B} (p : X ⟶ A) (h : f ⊚ p = g ⊚ p) :
    Cone (parallel f g) X where
  app | .one => p | .two => f ⊚ p
  naturality k := by
    cases k with
    | id i => exact (Category.id_comp _).trans (Category.comp_id _).symm
    | f => exact (Category.comp_id _).symm
    | g => exact h.symm.trans (Category.comp_id _).symm
-- #endregion

-- #region equaliser-limit
/-- The equaliser is the limit of the diagram `parallel f g`. -/
theorem equaliser_iff_limit {A B E : Obj} {f g : A ⟶ B} (e : E ⟶ A) (h : f ⊚ e = g ⊚ e) :
    IsEqualiser f g e ↔ IsLimit (forkCone e h)
-- #endregion
  := by
  constructor
  · intro H
    refine ⟨?_, ?_⟩
    · intro c μ
      have h₁ : f ⊚ μ.app .one = μ.app .two := (μ.naturality ParHom.f).trans (Category.comp_id _)
      have h₂ : g ⊚ μ.app .one = μ.app .two := (μ.naturality ParHom.g).trans (Category.comp_id _)
      obtain ⟨m, hm⟩ := H.factor (μ.app .one) (h₁.trans h₂.symm)
      refine ⟨m, NatTrans.ext fun j => ?_⟩
      cases j with
      | one => exact hm
      | two => exact (Category.assoc f e m).trans ((congrArg (f ⊚ ·) hm).trans h₁)
    · intro c m n hmn
      exact H.unique m n (congrArg (fun μ => NatTrans.app μ Par.one) hmn)
  · intro H
    refine ⟨h, ?_, ?_⟩
    · intro X p hp
      obtain ⟨m, hm⟩ := H.factor (forkCone p hp)
      exact ⟨m, congrArg (fun μ => NatTrans.app μ Par.one) hm⟩
    · intro X m n hmn
      refine H.unique m n (NatTrans.ext fun j => ?_)
      cases j with
      | one => exact hmn
      | two => exact (Category.assoc f e m).trans ((congrArg (f ⊚ ·) hmn).trans (Category.assoc f e n).symm)

-- #region cospan-diagram
def cospan {A B C : Obj} (f : A ⟶ C) (g : B ⟶ C) : Functor Cospan Obj where
  obj | .one => A | .two => B | .three => C
  map k := match k with
    | CospanHom.id _ => 𝟙 _
    | CospanHom.f => f
    | CospanHom.g => g
  map_id _ := rfl
  map_comp b a := by
    cases b <;> cases a <;> first | exact (Category.id_comp _).symm | exact (Category.comp_id _).symm

/-- Two arrows that close the square give a cone. The third projection is the diagonal. -/
def squareCone {A B C X : Obj} {f : A ⟶ C} {g : B ⟶ C} (p : X ⟶ A) (q : X ⟶ B)
    (h : f ⊚ p = g ⊚ q) : Cone (cospan f g) X where
  app | .one => p | .two => q | .three => f ⊚ p
  naturality k := by
    cases k with
    | id i => exact (Category.id_comp _).trans (Category.comp_id _).symm
    | f => exact (Category.comp_id _).symm
    | g => exact h.symm.trans (Category.comp_id _).symm
-- #endregion

-- #region pullback-limit
theorem pullback_iff_limit {A B C P : Obj} {f : A ⟶ C} {g : B ⟶ C} (p : P ⟶ A) (q : P ⟶ B)
    (h : f ⊚ p = g ⊚ q) : IsPullback f g p q ↔ IsLimit (squareCone p q h)
-- #endregion
  := by
  constructor
  · intro H
    refine ⟨?_, ?_⟩
    · intro c μ
      have h₁ : f ⊚ μ.app .one = μ.app .three := (μ.naturality CospanHom.f).trans (Category.comp_id _)
      have h₂ : g ⊚ μ.app .two = μ.app .three := (μ.naturality CospanHom.g).trans (Category.comp_id _)
      obtain ⟨m, hp, hq⟩ := H.factor (μ.app .one) (μ.app .two) (h₁.trans h₂.symm)
      refine ⟨m, NatTrans.ext fun j => ?_⟩
      cases j with
      | one => exact hp
      | two => exact hq
      | three => exact (Category.assoc f p m).trans ((congrArg (f ⊚ ·) hp).trans h₁)
    · intro c m n hmn
      exact H.unique m n (congrArg (fun μ => NatTrans.app μ Cospan.one) hmn)
        (congrArg (fun μ => NatTrans.app μ Cospan.two) hmn)
  · intro H
    refine ⟨h, ?_, ?_⟩
    · intro X p' q' h'
      obtain ⟨m, hm⟩ := H.factor (squareCone p' q' h')
      exact ⟨m, congrArg (fun μ => NatTrans.app μ Cospan.one) hm,
        congrArg (fun μ => NatTrans.app μ Cospan.two) hm⟩
    · intro X m n hp hq
      refine H.unique m n (NatTrans.ext fun j => ?_)
      cases j with
      | one => exact hp
      | two => exact hq
      | three => exact (Category.assoc f p m).trans ((congrArg (f ⊚ ·) hp).trans (Category.assoc f p n).symm)

/-! ## The mirror images -/

-- #region coequaliser
/-- `q` is a coequaliser of `f` and `g`: the mirror image of `IsEqualiser`. -/
structure IsCoequaliser {A B Q : Obj} (f g : A ⟶ B) (q : B ⟶ Q) : Prop where
  agree : q ⊚ f = q ⊚ g
  factor : ∀ {X : Obj} (h : B ⟶ X), h ⊚ f = h ⊚ g → ∃ m : Q ⟶ X, m ⊚ q = h
  unique : ∀ {X : Obj} (m n : Q ⟶ X), m ⊚ q = n ⊚ q → m = n
-- #endregion

-- #region pushout
/-- `Q` with `i` and `j` is a pushout of `f` and `g`: the mirror image of `IsPullback`. -/
structure IsPushout {A B C Q : Obj} (f : C ⟶ A) (g : C ⟶ B) (i : A ⟶ Q) (j : B ⟶ Q) : Prop where
  square : i ⊚ f = j ⊚ g
  factor : ∀ {X : Obj} (i' : A ⟶ X) (j' : B ⟶ X), i' ⊚ f = j' ⊚ g →
    ∃ m : Q ⟶ X, m ⊚ i = i' ∧ m ⊚ j = j'
  unique : ∀ {X : Obj} (m n : Q ⟶ X), m ⊚ i = n ⊚ i → m ⊚ j = n ⊚ j → m = n
-- #endregion

-- #region coequaliser-op
/-- A coequaliser is an equaliser in the opposite category. Both directions only repackage. -/
theorem coequaliser_iff_op {A B Q : Obj} (f g : A ⟶ B) (q : B ⟶ Q) :
    IsCoequaliser f g q ↔
      IsEqualiser (Obj := Op Obj) (A := ⟨B⟩) (B := ⟨A⟩) (E := ⟨Q⟩) f g q :=
  ⟨fun H => ⟨H.agree, fun p => H.factor p, fun m n => H.unique m n⟩,
   fun H => ⟨H.agree, fun h => H.factor (X := ⟨_⟩) h, fun m n => H.unique (X := ⟨_⟩) m n⟩⟩
-- #endregion

end

-- #region cocone
/-- A cocone under `D`: the natural transformation now ends in the constant functor. -/
abbrev Cocone {J : Type u₁} [Category.{u₁, v₁} J] {C : Type u₂} [Category.{u₂, v₂} C]
    (D : Functor J C) (c : C) := NatTrans D (Functor.const J c)
-- #endregion

/-! ## In the category of types -/

-- #region type-equaliser
/-- The elements of `A` on which `f` and `g` agree, each with a proof that they do. -/
def Agree {A B : Type} (f g : A → B) : Type := { x : A // f x = g x }

theorem agree_isEqualiser {A B : Type} (f g : A → B) :
    IsEqualiser (Obj := Type) f g (fun s : Agree f g => s.val) where
  agree := funext fun s => s.property
  factor p h := ⟨fun x => ⟨p x, congrFun h x⟩, rfl⟩
  unique _ _ h := funext fun x => Subtype.ext (congrFun h x)
-- #endregion

-- #region type-pullback
/-- The pairs on which `f` and `g` agree. -/
def Join {A B C : Type} (f : A → C) (g : B → C) : Type := { s : A × B // f s.1 = g s.2 }

theorem join_isPullback {A B C : Type} (f : A → C) (g : B → C) :
    IsPullback (Obj := Type) f g (fun s : Join f g => s.val.1) (fun s => s.val.2) where
  square := funext fun s => s.property
  factor p q h := ⟨fun x => ⟨(p x, q x), congrFun h x⟩, rfl, rfl⟩
  unique _ _ hp hq := funext fun x => Subtype.ext (Prod.ext (congrFun hp x) (congrFun hq x))
-- #endregion

-- #region sql
structure Person where
  name : String
  food : String

def left  : List Person := [⟨"Ada", "curry"⟩, ⟨"Ben", "pizza"⟩, ⟨"Cem", "curry"⟩]
def right : List Person := [⟨"Dia", "curry"⟩, ⟨"Eve", "soup"⟩, ⟨"Fay", "pizza"⟩, ⟨"Gil", "curry"⟩]

/-- `SELECT * FROM left, right WHERE left.food = right.food` -/
def join (xs ys : List Person) : List (String × String) :=
  ((xs.flatMap fun x => ys.map fun y => (x, y))      -- FROM: all pairs
    |>.filter fun s => s.1.food == s.2.food)         -- WHERE: keep those that agree
    |>.map fun s => (s.1.name, s.2.name)

example : join left right =
    [("Ada", "Dia"), ("Ada", "Gil"), ("Ben", "Fay"), ("Cem", "Dia"), ("Cem", "Gil")] := by decide
-- #endregion

-- #region checksum
structure Message where
  body : List Nat
  checksum : Nat

def stored   (m : Message) : Nat := m.checksum
def computed (m : Message) : Nat := m.body.sum % 10

/-- The intact messages: an equaliser. Its members carry the proof that the check succeeded. -/
def Intact : Type := Agree stored computed

/-- Reading a message is an arrow into the equaliser, once we allow it to fail. -/
def check (m : Message) : Option Intact :=
  if h : stored m = computed m then some ⟨m, h⟩ else none
-- #endregion

-- #region quot
/-- Two points of `B` are to be glued if some `a` asks for it. -/
def Glue {A B : Type} (f g : A → B) (x y : B) : Prop := ∃ a, f a = x ∧ g a = y

/-- The set of classes. Lean builds the generated equivalence relation by itself. -/
def Coeq {A B : Type} (f g : A → B) : Type := Quot (Glue f g)

/-- Each point goes to its class. -/
def Coeq.mk {A B : Type} (f g : A → B) : B → Coeq f g := Quot.mk (Glue f g)
-- #endregion

-- #region hom-examples
/-- `C(e, -)` and a product: a function that returns a pair is a pair of functions. -/
def split {E A B : Type} (h : E → A × B) : (E → A) × (E → B) :=
  (fun e => (h e).1, fun e => (h e).2)
def both {E A B : Type} (p : (E → A) × (E → B)) : E → A × B := fun e => (p.1 e, p.2 e)

example {E A B : Type} (h : E → A × B) : both (split h) = h := rfl
example {E A B : Type} (p : (E → A) × (E → B)) : split (both p) = p := rfl

/-- `C(-, c)` and a coproduct: a function out of a sum is again a pair of functions. -/
def branches {A B C : Type} (h : A ⊕ B → C) : (A → C) × (B → C) :=
  (fun a => h (.inl a), fun b => h (.inr b))
def byCases {A B C : Type} (p : (A → C) × (B → C)) : A ⊕ B → C
  | .inl a => p.1 a
  | .inr b => p.2 b

example {A B C : Type} (h : A ⊕ B → C) : byCases (branches h) = h := by
  funext s
  cases s <;> rfl
example {A B C : Type} (p : (A → C) × (B → C)) : branches (byCases p) = p := rfl
-- #endregion

/-! ## Functors and limits -/

section
variable {J : Type u₁} [Category.{u₁, v₁} J] {C : Type u₂} [Category.{u₂, v₂} C]
  {D : Type u₃} [Category.{u₃, v₃} D]

-- #region cone-map
/-- A functor `F` sends a cone over `K` to a cone over `F ∘ K`. This always works. -/
def mapCone (F : Functor C D) {K : Functor J C} {c : C} (μ : Cone K c) :
    Cone (F.comp K) (F.obj c) where
  app j := F.map (μ.app j)
  naturality {i j} k :=
    let p (i : J) : c ⟶ K.obj i := μ.app i
    calc F.map (K.map k) ⊚ F.map (p i)
      _ = F.map (K.map k ⊚ p i) := (F.map_comp _ _).symm
      _ = F.map (p j) := congrArg F.map ((μ.naturality k).trans (Category.comp_id _))
      _ = F.map (p j) ⊚ 𝟙 (F.obj c) := (Category.comp_id _).symm
-- #endregion

-- #region preserves
/-- `F` preserves the limit of `K`: limit cones over `K` go to limit cones. -/
def PreservesLimit (F : Functor C D) (K : Functor J C) : Prop :=
  ∀ {l : C} (π : Cone K l), IsLimit π → IsLimit (mapCone F π)

/-- `F` reflects the limit of `K`: whatever becomes a limit cone was one already. -/
def ReflectsLimit (F : Functor C D) (K : Functor J C) : Prop :=
  ∀ {l : C} (π : Cone K l), IsLimit (mapCone F π) → IsLimit π
-- #endregion
end

end Cats.II.L3_1
