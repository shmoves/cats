/-
Lecture II 6.1: Examples of adjunctions. Definitions used by the exercises.
`Adjunction` is in `Cats/Adjunction.lean`, cones and limits in `Cats/Limits.lean`.
-/
import Cats.Adjunction
import Cats.Limits
import Cats.I.L2_1.Defs
namespace Cats.II.L6_1
open Cats Cats.I.L2_1

universe u v u₁ v₁ u₂ v₂

/-! ## The correspondence, computed from unit and counit -/

section
variable {C : Type u₁} [Category.{u₁, v₁} C] {D : Type u₂} [Category.{u₂, v₂} D]
  {L : Functor D C} {R : Functor C D}

-- #region transpose
/-- From an arrow of `C` to an arrow of `D`: map with `R`, and put the unit in front.
This is `φ` of Lecture 5.2. -/
def toRight (adj : Adjunction L R) {d : D} {c : C} (f : L.obj d ⟶ c) : d ⟶ R.obj c :=
  R.map f ⊚ adj.unit.app d

/-- And back, `ψ`: map with `L`, and put the counit behind. -/
def toLeft (adj : Adjunction L R) {d : D} {c : C} (g : d ⟶ R.obj c) : L.obj d ⟶ c :=
  adj.counit.app c ⊚ L.map g
-- #endregion

-- #region round-trips
/-- One round trip uses the first triangle identity... -/
theorem toLeft_toRight (adj : Adjunction L R) {d : D} {c : C} (f : L.obj d ⟶ c) :
    toLeft adj (toRight adj f) = f := by
  let ε (x : C) : L.obj (R.obj x) ⟶ x := adj.counit.app x
  let η (x : D) : x ⟶ R.obj (L.obj x) := adj.unit.app x
  have nat : ε c ⊚ L.map (R.map f) = f ⊚ ε (L.obj d) := (adj.counit.naturality f).symm
  calc ε c ⊚ L.map (R.map f ⊚ η d)
    _ = ε c ⊚ (L.map (R.map f) ⊚ L.map (η d)) := by rw [L.map_comp]
    _ = (ε c ⊚ L.map (R.map f)) ⊚ L.map (η d) := (Category.assoc _ _ _).symm
    _ = (f ⊚ ε (L.obj d)) ⊚ L.map (η d)       := by rw [nat]
    _ = f ⊚ (ε (L.obj d) ⊚ L.map (η d))       := Category.assoc _ _ _
    _ = f ⊚ 𝟙 (L.obj d)                       := congrArg (f ⊚ ·) (adj.triangle_left d)
    _ = f                                     := Category.comp_id f

/-- ...and the other one the second. -/
theorem toRight_toLeft (adj : Adjunction L R) {d : D} {c : C} (g : d ⟶ R.obj c) :
    toRight adj (toLeft adj g) = g := by
  let ε (x : C) : L.obj (R.obj x) ⟶ x := adj.counit.app x
  let η (x : D) : x ⟶ R.obj (L.obj x) := adj.unit.app x
  have nat : R.map (L.map g) ⊚ η d = η (R.obj c) ⊚ g := adj.unit.naturality g
  calc R.map (ε c ⊚ L.map g) ⊚ η d
    _ = (R.map (ε c) ⊚ R.map (L.map g)) ⊚ η d := by rw [R.map_comp]
    _ = R.map (ε c) ⊚ (R.map (L.map g) ⊚ η d) := Category.assoc _ _ _
    _ = R.map (ε c) ⊚ (η (R.obj c) ⊚ g)       := by rw [nat]
    _ = (R.map (ε c) ⊚ η (R.obj c)) ⊚ g       := (Category.assoc _ _ _).symm
    _ = 𝟙 (R.obj c) ⊚ g                       := congrArg (· ⊚ g) (adj.triangle_right c)
    _ = g                                     := Category.id_comp g
-- #endregion

-- #region transpose-natural
/-- Naturality on the side of `C`: an arrow `k` after `f` becomes `R k` after its partner. -/
theorem toRight_after (adj : Adjunction L R) {d : D} {c c' : C} (f : L.obj d ⟶ c) (k : c ⟶ c') :
    toRight adj (k ⊚ f) = R.map k ⊚ toRight adj f := by
  let η (x : D) : x ⟶ R.obj (L.obj x) := adj.unit.app x
  show R.map (k ⊚ f) ⊚ η d = R.map k ⊚ (R.map f ⊚ η d)
  rw [R.map_comp, Category.assoc]

/-- Naturality on the side of `D`: `L h` before `f` becomes `h` before its partner. -/
theorem toRight_before (adj : Adjunction L R) {d d' : D} {c : C} (f : L.obj d ⟶ c) (h : d' ⟶ d) :
    toRight adj (f ⊚ L.map h) = toRight adj f ⊚ h := by
  let η (x : D) : x ⟶ R.obj (L.obj x) := adj.unit.app x
  have nat : R.map (L.map h) ⊚ η d' = η d ⊚ h := adj.unit.naturality h
  show R.map (f ⊚ L.map h) ⊚ η d' = (R.map f ⊚ η d) ⊚ h
  rw [R.map_comp, Category.assoc, nat, Category.assoc]
-- #endregion

/-! ## An adjoint, one object at a time -/

-- #region universal
/-- A universal arrow from `L` to `c`: an object `obj` of `D` with an arrow `L obj ⟶ c`, such that
arrows `L d ⟶ c` correspond one-to-one to arrows `d ⟶ obj`. No second functor is mentioned. -/
structure Universal (L : Functor D C) (c : C) where
  obj   : D
  arrow : L.obj obj ⟶ c
  lift  : {d : D} → (L.obj d ⟶ c) → (d ⟶ obj)
  fits  : ∀ {d : D} (f : L.obj d ⟶ c), arrow ⊚ L.map (lift f) = f
  only  : ∀ {d : D} (g : d ⟶ obj), lift (arrow ⊚ L.map g) = g
-- #endregion

theorem Universal.ext {L : Functor D C} {c : C} (u : Universal L c) {d : D} {g h : d ⟶ u.obj}
    (e : u.arrow ⊚ L.map g = u.arrow ⊚ L.map h) : g = h := by
  rw [← u.only g, e, u.only]

-- #region right-adjoint
/-- With a universal arrow for every `c`, the objects form a functor.
What it does to an arrow `k` is forced: it is the partner of `k ⊚ arrow`. -/
def rightAdjoint (L : Functor D C) (un : ∀ c, Universal L c) : Functor C D where
  obj c := (un c).obj
  map {c c'} k := (un c').lift (k ⊚ (un c).arrow)
  map_id c := by
    apply (un c).ext
    rw [(un c).fits, Category.id_comp, L.map_id, Category.comp_id]
  map_comp {c c' c''} k' k := by
    apply (un c'').ext
    rw [(un c'').fits, L.map_comp, ← Category.assoc, (un c'').fits, Category.assoc, Category.assoc,
      (un c').fits]
-- #endregion

-- #region adjunction-of-universal
/-- And this functor is right adjoint to `L`. The universal arrows are the counit. -/
def adjunctionOfUniversal (L : Functor D C) (un : ∀ c, Universal L c) :
    Adjunction L (rightAdjoint L un) where
  unit :=
    { app := fun d => (un (L.obj d)).lift (𝟙 (L.obj d))
      naturality := fun {d d'} h => by
        apply (un (L.obj d')).ext
        show _ ⊚ L.map ((un (L.obj d')).lift (L.map h ⊚ (un (L.obj d)).arrow)
          ⊚ (un (L.obj d)).lift (𝟙 (L.obj d))) = _ ⊚ L.map ((un (L.obj d')).lift (𝟙 (L.obj d')) ⊚ h)
        rw [L.map_comp, L.map_comp, ← Category.assoc, ← Category.assoc, (un _).fits, (un _).fits,
          Category.assoc, (un _).fits, Category.comp_id, Category.id_comp] }
  counit :=
    { app := fun c => (un c).arrow
      naturality := fun {c c'} k => ((un c').fits (k ⊚ (un c).arrow)).symm }
  triangle_left d := (un (L.obj d)).fits (𝟙 (L.obj d))
  triangle_right c := by
    apply (un c).ext
    show _ ⊚ L.map ((un c).lift ((un c).arrow ⊚ (un (L.obj (un c).obj)).arrow)
      ⊚ (un (L.obj (un c).obj)).lift (𝟙 (L.obj (un c).obj))) = _ ⊚ L.map (𝟙 (un c).obj)
    rw [L.map_comp, ← Category.assoc, (un c).fits, Category.assoc, (un _).fits, L.map_id]
-- #endregion

end

/-! ## Product: right adjoint of the diagonal -/

-- #region diagonal
/-- The diagonal functor makes two copies. Its target is the product category. -/
def diag (C : Type u) [Category.{u, v} C] : Functor C (C × C) where
  obj c := (c, c)
  map f := (f, f)
  map_id _ := rfl
  map_comp _ _ := rfl
-- #endregion

-- #region products
/-- A product for every two objects, as in Lecture I 8.1. The three equations say that
`m ↦ (fst ⊚ m, snd ⊚ m)` and `pair` undo each other. -/
class Products (C : Type u) [Category.{u, v} C] where
  prod : C → C → C
  fst  : {a b : C} → (prod a b ⟶ a)
  snd  : {a b : C} → (prod a b ⟶ b)
  pair : {c a b : C} → (c ⟶ a) → (c ⟶ b) → (c ⟶ prod a b)
  fst_pair : ∀ {c a b : C} (p : c ⟶ a) (q : c ⟶ b), fst ⊚ pair p q = p
  snd_pair : ∀ {c a b : C} (p : c ⟶ a) (q : c ⟶ b), snd ⊚ pair p q = q
  pair_eta : ∀ {c a b : C} (m : c ⟶ prod a b), pair (fst ⊚ m) (snd ⊚ m) = m
-- #endregion

export Products (prod fst snd pair fst_pair snd_pair pair_eta)

section
variable {C : Type u} [Category.{u, v} C] [Products C]

/-- "Doing something first": an arrow before a pairing goes into both halves. -/
theorem pair_before {x c a b : C} (p : c ⟶ a) (q : c ⟶ b) (h : x ⟶ c) :
    pair p q ⊚ h = pair (p ⊚ h) (q ⊚ h) := by
  rw [← pair_eta (pair p q ⊚ h), ← Category.assoc, ← Category.assoc, fst_pair, snd_pair]

/-- `h × k` after a pairing works on each half. -/
theorem pair_pair {x a b a' b' : C} (h : a ⟶ a') (k : b ⟶ b') (p : x ⟶ a) (q : x ⟶ b) :
    pair (h ⊚ fst) (k ⊚ snd) ⊚ pair p q = pair (h ⊚ p) (k ⊚ q) := by
  rw [pair_before, Category.assoc, Category.assoc, fst_pair, snd_pair]

-- #region product-functor
/-- `×` as a functor from pairs. On arrows: each half gets its own arrow. -/
def productFunctor (C : Type u) [Category.{u, v} C] [Products C] : Functor (C × C) C where
  obj P := prod P.1 P.2
  map h := pair (h.1 ⊚ fst) (h.2 ⊚ snd)
  map_id P := by
    show pair (𝟙 P.1 ⊚ fst) (𝟙 P.2 ⊚ snd) = _
    rw [Category.id_comp, Category.id_comp, ← Category.comp_id (fst (a := P.1) (b := P.2)),
      ← Category.comp_id (snd (a := P.1) (b := P.2)), pair_eta]
  map_comp h k := by
    show pair ((h.1 ⊚ k.1) ⊚ fst) ((h.2 ⊚ k.2) ⊚ snd) = _
    rw [Category.assoc, Category.assoc]
    exact (pair_pair h.1 h.2 _ _).symm
-- #endregion

-- #region product-adjunction
/-- `Δ ⊣ ×`. Unit: copy. Counit: the two projections, as one arrow between pairs. -/
def productAdjunction (C : Type u) [Category.{u, v} C] [Products C] :
    Adjunction (diag C) (productFunctor C) where
  unit :=
    { app := fun c => pair (𝟙 c) (𝟙 c)
      naturality := fun {c c'} f => by
        show pair (f ⊚ fst) (f ⊚ snd) ⊚ pair (𝟙 c) (𝟙 c) = pair (𝟙 c') (𝟙 c') ⊚ f
        rw [pair_pair, pair_before, Category.comp_id, Category.id_comp] }
  counit :=
    { app := fun P => (fst, snd)
      naturality := fun {P Q} h => by
        show (h.1 ⊚ fst, h.2 ⊚ snd) = (fst ⊚ pair (h.1 ⊚ fst) (h.2 ⊚ snd), snd ⊚ pair (h.1 ⊚ fst) (h.2 ⊚ snd))
        rw [fst_pair, snd_pair] }
  triangle_left c := by
    show (fst ⊚ pair (𝟙 c) (𝟙 c), snd ⊚ pair (𝟙 c) (𝟙 c)) = (𝟙 c, 𝟙 c)
    rw [fst_pair, snd_pair]
  triangle_right P := by
    show pair (fst ⊚ fst) (snd ⊚ snd) ⊚ pair (𝟙 (prod P.1 P.2)) (𝟙 (prod P.1 P.2)) = 𝟙 (prod P.1 P.2)
    rw [pair_pair, pair_eta]
-- #endregion
end

-- #region type-products
instance : Products Type where
  prod A B := A × B
  fst      := fun s => s.1
  snd      := fun s => s.2
  pair p q := fun x => (p x, q x)
  fst_pair _ _ := rfl
  snd_pair _ _ := rfl
  pair_eta _ := rfl
-- #endregion

-- #region product-values
def isLong (s : String) : Bool := s.length > 3
/-- The pair of functions, as one arrow `Δ String ⟶ (Nat, Bool)`, and its partner. -/
def both : String → Nat × Bool :=
  toRight (productAdjunction Type) (d := String) (c := (Nat, Bool)) (String.length, isLong)

example : both "horse" = (5, true) := rfl
example : (toLeft (productAdjunction Type) (c := (Nat, Bool)) both).1 "horse" = 5 := rfl
-- #endregion

/-! ## Terminal object: right adjoint of the functor to the one-object category -/

-- #region one-category
/-- One object and its identity. -/
instance : Category Unit where
  Hom _ _ := Unit
  id _ := ()
  comp _ _ := ()
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- The only functor to it. -/
def bang (C : Type u) [Category.{u, v} C] : Functor C Unit where
  obj _ := ()
  map _ := ()
  map_id _ := rfl
  map_comp _ _ := rfl

/-- A functor from it is a choice of one object. -/
def pick {C : Type u} [Category.{u, v} C] (c : C) : Functor Unit C where
  obj _ := c
  map _ := 𝟙 c
  map_id _ := rfl
  map_comp _ _ := (Category.id_comp _).symm
-- #endregion

-- #region terminal-adjunction
/-- If `t` is terminal, then `pick t` is right adjoint to `bang`. The unit is the family of
arrows `d ⟶ t`; everything else is an equation between arrows into `t`. -/
def terminalAdjunction {C : Type u} [Category.{u, v} C] (t : C) (to : ∀ d, d ⟶ t)
    (only : ∀ {d} (f g : d ⟶ t), f = g) : Adjunction (bang C) (pick t) where
  unit   := { app := fun d => to d, naturality := fun _ => only _ _ }
  counit := { app := fun _ => (), naturality := fun _ => rfl }
  triangle_left _ := rfl
  triangle_right _ := only _ _
-- #endregion

/-! ## Currying -/

-- #region times
/-- `– × A`: pair with a fixed type `A`. -/
def times (A : Type) : Functor Type Type where
  obj Z := Z × A
  map h := fun (z, a) => (h z, a)
  map_id _ := rfl
  map_comp _ _ := rfl
-- #endregion

-- #region power
/-- `(–)^A`: functions out of the same fixed `A`. On arrows: compose after. -/
def power (A : Type) : Functor Type Type where
  obj B := A → B
  map k := fun u => fun a => k (u a)
  map_id _ := rfl
  map_comp _ _ := rfl
-- #endregion

-- #region curry-adjunction
/-- `(– × A) ⊣ (–)^A`. Every law holds by computing both sides. -/
def curryAdjunction (A : Type) : Adjunction (times A) (power A) where
  unit   := { app := fun _ => fun z => fun (a : A) => (z, a), naturality := fun _ => rfl }
  counit := { app := fun B => fun ((u, a) : (A → B) × A) => (u a : B), naturality := fun _ => rfl }
  triangle_left _ := rfl
  triangle_right _ := rfl
-- #endregion

-- #region curry-is-transpose
variable {Z A B : Type}

/-- The way right is `curry`, the way left is `uncurry`. -/
example (g : Z × A → B) :
    toRight (curryAdjunction A) (c := B) g = fun z => fun a => g (z, a) := rfl
example (h : Z → (A → B)) :
    toLeft (curryAdjunction A) (d := Z) h = fun (z, a) => h z a := rfl
-- #endregion

-- #region curry-values
def price : Nat × Nat → Nat := fun (n, p) => n * p

def priceOf : Nat → (Nat → Nat) :=
  toRight (curryAdjunction Nat) price

example : priceOf 3 7 = 21 := rfl
example : List.map (priceOf 3) [5, 7, 10] = [15, 21, 30] := rfl
-- #endregion

-- #region closed
/-- Function objects for a fixed `a`, in any category with products: `exp b` is `b^a`.
`eval_lam` and `lam_eval` say that `lam` and "follow by `eval`" undo each other. -/
class Exponentials {C : Type u} [Category.{u, v} C] [Products C] (a : C) where
  exp  : C → C
  eval : {b : C} → (prod (exp b) a ⟶ b)
  lam  : {z b : C} → (prod z a ⟶ b) → (z ⟶ exp b)
  eval_lam : ∀ {z b : C} (g : prod z a ⟶ b), eval ⊚ pair (lam g ⊚ fst) snd = g
  lam_eval : ∀ {z b : C} (h : z ⟶ exp b), lam (eval ⊚ pair (h ⊚ fst) snd) = h
-- #endregion

-- #region curry-general
/-- `– × a` in any category with products. -/
def timesObj {C : Type u} [Category.{u, v} C] [Products C] (a : C) : Functor C C where
  obj z := prod z a
  map h := pair (h ⊚ fst) snd                       -- h × id
  map_id z := by
    have := pair_eta (𝟙 (prod z a))
    rwa [Category.comp_id, Category.comp_id, ← Category.id_comp fst] at this
  map_comp h k := by
    rw [pair_before, Category.assoc h fst, fst_pair, snd_pair, Category.assoc]

/-- A function object is a universal arrow, so the adjunction needs no new work. -/
def expUniversal {C : Type u} [Category.{u, v} C] [Products C] (a : C) [Exponentials a] (b : C) :
    Universal (timesObj a) b where
  obj   := Exponentials.exp a b
  arrow := Exponentials.eval
  lift  := Exponentials.lam
  fits  := Exponentials.eval_lam
  only  := Exponentials.lam_eval

def closedAdjunction {C : Type u} [Category.{u, v} C] [Products C] (a : C) [Exponentials a] :
    Adjunction (timesObj a) (rightAdjoint (timesObj a) (expUniversal a)) :=
  adjunctionOfUniversal _ _
-- #endregion

/-! ## Limits -/

section
variable {J : Type u₁} [Category.{u₁, v₁} J] {C : Type u₂} [Category.{u₂, v₂} C]

-- #region delta
/-- The big diagonal, from Lecture 2.1: `c` goes to the constant functor `Δ_c`. -/
def delta (J : Type u₁) [Category.{u₁, v₁} J] (C : Type u₂) [Category.{u₂, v₂} C] :
    Functor C (Functor J C) where
  obj c := Functor.const J c
  map f :=
    { app := fun _ => f
      naturality := fun _ => (Category.id_comp f).trans (Category.comp_id f).symm }
  map_id _ := rfl
  map_comp _ _ := rfl
-- #endregion

-- #region limit-universal
/-- A limit cone over `K` is a universal arrow from `Δ` to `K`. -/
noncomputable def limitUniversal {K : Functor J C} {l : C} (π : Cone K l) (lim : IsLimit π) :
    Universal (delta J C) K where
  obj   := l
  arrow := π
  lift μ := Classical.choose (lim.factor μ)          -- the arrow that belongs to the cone μ
  fits μ := Classical.choose_spec (lim.factor μ)
  only g := lim.unique _ _ (Classical.choose_spec (lim.factor (π.precomp g)))
-- #endregion

-- #region limit-adjunction
/-- If every diagram of shape `J` has a limit cone, then `Δ ⊣ lim`. -/
noncomputable def limitAdjunction (l : Functor J C → C) (π : ∀ K, Cone K (l K))
    (lim : ∀ K, IsLimit (π K)) :
    Adjunction (delta J C) (rightAdjoint (delta J C) fun K => limitUniversal (π K) (lim K)) :=
  adjunctionOfUniversal _ _
-- #endregion
end

/-! ## Orders -/

-- #region order
/-- A preorder, as in Lecture I 3.1. -/
class Order (P : Type) where
  le    : P → P → Prop
  refl  : ∀ a, le a a
  trans : ∀ {a b c}, le a b → le b c → le a c

infix:50 " ≼ " => Order.le

/-- `Pts P` has the elements of `P` as objects, and at most one arrow between two of them. -/
structure Pts (P : Type) where
  val : P

instance (P : Type) [Order P] : Category (Pts P) where
  Hom a b := PLift (a.val ≼ b.val)
  id a := ⟨Order.refl a.val⟩
  comp g f := ⟨Order.trans f.down g.down⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl
-- #endregion

-- #region galois
/-- `f` and `g` are a Galois connection: the two questions always have the same answer. -/
def Galois {P Q : Type} [Order P] [Order Q] (f : P → Q) (g : Q → P) : Prop :=
  ∀ p q, f p ≼ q ↔ p ≼ g q
-- #endregion

-- #region mono
/-- An order-preserving function is a functor. -/
def monotone {P Q : Type} [Order P] [Order Q] (f : P → Q) (mono : ∀ {a b}, a ≼ b → f a ≼ f b) :
    Functor (Pts P) (Pts Q) where
  obj a := ⟨f a.val⟩
  map h := ⟨mono h.down⟩
  map_id _ := rfl
  map_comp _ _ := rfl
-- #endregion

-- #region galois-adjunction
/-- A Galois connection between order-preserving functions is an adjunction. The unit is `f p ≼ f p`,
read from right to left. All equations hold because two arrows with the same ends are equal. -/
def galoisAdjunction {P Q : Type} [Order P] [Order Q] {f : P → Q} {g : Q → P}
    (fm : ∀ {a b}, a ≼ b → f a ≼ f b) (gm : ∀ {a b}, a ≼ b → g a ≼ g b) (h : Galois f g) :
    Adjunction (monotone f fm) (monotone g gm) where
  unit   := { app := fun p => ⟨(h p.val _).mp (Order.refl _)⟩, naturality := fun _ => rfl }
  counit := { app := fun q => ⟨(h _ q.val).mpr (Order.refl _)⟩, naturality := fun _ => rfl }
  triangle_left _ := rfl
  triangle_right _ := rfl
-- #endregion

-- #region nat-order
instance : Order Nat where
  le := (· ≤ ·)
  refl := Nat.le_refl
  trans := Nat.le_trans
-- #endregion

/-! ## Subsets -/

-- #region subsets
/-- A subset of `X`, as a yes/no question about its elements (Lecture I 2.1). -/
def Sub (X : Type) : Type := X → Prop

/-- The order on subsets is inclusion: every member of `S` is a member of `T`. -/
instance (X : Type) : Order (Sub X) where
  le S T := ∀ x, S x → T x
  refl _ := fun _ h => h
  trans h k := fun x hx => k x (h x hx)
-- #endregion

-- #region three-maps
variable {X Y : Type}

/-- The points of `Y` hit by *some* member of `S`. -/
def image (f : X → Y) (S : Sub X) : Sub Y := fun y => ∃ x, f x = y ∧ S x

/-- The points of `X` that land in `T`. -/
def preimage (f : X → Y) (T : Sub Y) : Sub X := fun x => T (f x)

/-- The points of `Y` over which *all* points are members of `S`. -/
def allImage (f : X → Y) (S : Sub X) : Sub Y := fun y => ∀ x, f x = y → S x
-- #endregion

-- #region image-galois
/-- Image on the left of preimage. -/
theorem image_preimage (f : X → Y) : Galois (image f) (preimage f) := by
  intro S T
  constructor
  · intro h x hx                     -- h : every hit point is in T
    exact h (f x) ⟨x, rfl, hx⟩
  · intro h y hy                     -- hy : some x in S has f x = y
    obtain ⟨x, rfl, hx⟩ := hy
    exact h x hx

/-- Preimage on the left of the "for all" image. -/
theorem preimage_allImage (f : X → Y) : Galois (preimage f) (allImage f) := by
  intro T S
  constructor
  · intro h y hy x hx                -- hx : f x = y
    subst hx
    exact h x hy
  · intro h x hx
    exact h (f x) hx x rfl
-- #endregion

-- #region projection
/-- The three maps for the projection `(x, y) ↦ x`, written with quantifiers. -/
def someY (S : Sub (X × Y)) : Sub X := fun x => ∃ y, S (x, y)
def ignoreY (T : Sub X) : Sub (X × Y) := fun s => T s.1
def everyY (S : Sub (X × Y)) : Sub X := fun x => ∀ y, S (x, y)
-- #endregion

/-! ## What adjoints preserve -/

section
variable {J : Type u} [Category.{u, v} J] {C : Type u₁} [Category.{u₁, v₁} C]
  {D : Type u₂} [Category.{u₂, v₂} D]

-- #region map-cone
/-- A functor sends a cone over `K` to a cone over `R ∘ K` (Lecture 3.1). -/
def mapCone (R : Functor C D) {K : Functor J C} {c : C} (μ : Cone K c) :
    Cone (R.comp K) (R.obj c) where
  app j := R.map (μ.app j)
  naturality {i j} k :=
    let p (i : J) : c ⟶ K.obj i := μ.app i
    calc R.map (K.map k) ⊚ R.map (p i)
      _ = R.map (K.map k ⊚ p i) := (R.map_comp _ _).symm
      _ = R.map (p j) := congrArg R.map ((μ.naturality k).trans (Category.comp_id _))
      _ = R.map (p j) ⊚ 𝟙 (R.obj c) := (Category.comp_id _).symm
-- #endregion

-- #region transpose-cone
/-- The partners of the legs of a cone over `R ∘ K` form a cone over `K`. -/
def leftCone {L : Functor D C} {R : Functor C D} (adj : Adjunction L R) {K : Functor J C} {d : D}
    (μ : Cone (R.comp K) d) : Cone K (L.obj d) where
  app j := toLeft adj (d := d) (c := K.obj j) (μ.app j)
  naturality {i j} k := by
    let m (i : J) : d ⟶ R.obj (K.obj i) := μ.app i
    have tri : R.map (K.map k) ⊚ m i = m j := (μ.naturality k).trans (Category.comp_id _)
    have : K.map k ⊚ toLeft adj (m i) = toLeft adj (m j) := by
      rw [← toLeft_toRight adj (K.map k ⊚ toLeft adj (m i)), toRight_after, toRight_toLeft, tri]
    exact this.trans (Category.comp_id _).symm
-- #endregion

-- #region preserves-limits
/-- A right adjoint sends limit cones to limit cones. -/
theorem right_adjoint_preserves {L : Functor D C} {R : Functor C D} (adj : Adjunction L R)
    {K : Functor J C} {l : C} {π : Cone K l} (lim : IsLimit π) : IsLimit (mapCone R π) where
  factor {d} μ := by
    obtain ⟨f, hf⟩ := lim.factor (leftCone adj μ)        -- move the cone to C, factor it there
    refine ⟨toRight adj f, NatTrans.ext fun j => ?_⟩     -- and move the arrow back
    let p (j : J) : l ⟶ K.obj j := π.app j
    let m (j : J) : d ⟶ R.obj (K.obj j) := μ.app j
    have leg : p j ⊚ f = toLeft adj (m j) := congrArg (fun ν => NatTrans.app ν j) hf
    show R.map (p j) ⊚ toRight adj f = m j
    rw [← toRight_after, leg, toRight_toLeft]
  unique {d} g h e := by
    have same : toLeft adj g = toLeft adj h := by
      apply lim.unique
      apply NatTrans.ext
      intro j
      let p (j : J) : l ⟶ K.obj j := π.app j
      have leg : R.map (p j) ⊚ g = R.map (p j) ⊚ h := congrArg (fun ν => NatTrans.app ν j) e
      show p j ⊚ toLeft adj g = p j ⊚ toLeft adj h
      rw [← toLeft_toRight adj (p j ⊚ toLeft adj g), toRight_after, toRight_toLeft, leg,
        ← toLeft_toRight adj (p j ⊚ toLeft adj h), toRight_after, toRight_toLeft]
    rw [← toRight_toLeft adj g, same, toRight_toLeft]
-- #endregion
end

/-! ## Coproducts -/

-- #region coproduct
/-- `s` with `i` and `j` is a coproduct of `a` and `b` (Lecture I 5.1): every two arrows out of
`a` and `b` with a common end factor through `s` in exactly one way. -/
structure IsCoproduct {C : Type u} [Category.{u, v} C] {a b s : C} (i : a ⟶ s) (j : b ⟶ s) :
    Prop where
  factor : ∀ {x : C} (p : a ⟶ x) (q : b ⟶ x), ∃ m : s ⟶ x, m ⊚ i = p ∧ m ⊚ j = q
  unique : ∀ {x : C} (m n : s ⟶ x), m ⊚ i = n ⊚ i → m ⊚ j = n ⊚ j → m = n
-- #endregion

-- #region sum-coproduct
theorem sum_isCoproduct (A B : Type) :
    IsCoproduct (C := Type) (s := A ⊕ B) (Sum.inl : A → A ⊕ B) (Sum.inr : B → A ⊕ B) where
  factor p q := ⟨fun | .inl a => p a | .inr b => q b, rfl, rfl⟩
  unique m n h k := by
    funext x
    cases x with
    | inl a => exact congrFun h a
    | inr b => exact congrFun k b
-- #endregion

-- #region sum-functor
/-- `+` as a functor from pairs of types. On arrows: each side gets its own function. -/
def sumFunctor : Functor (Type × Type) Type where
  obj P := P.1 ⊕ P.2
  map h := fun | .inl a => .inl (h.1 a) | .inr b => .inr (h.2 b)
  map_id _ := by funext s; cases s <;> rfl
  map_comp _ _ := by funext s; cases s <;> rfl
-- #endregion

-- #region option-functor
def optionFunctor : Functor Type Type where
  obj A := Option A
  map f := Option.map f
  map_id _ := by funext o; cases o <;> rfl
  map_comp _ _ := by funext o; cases o <;> rfl
-- #endregion

end Cats.II.L6_1
