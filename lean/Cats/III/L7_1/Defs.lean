/-
Lecture III 7.1: Natural transformations as ends. Definitions used by the chapter and the exercises.
The shared file `Cats/End.lean` has `Prof` and `End`.
-/
import Cats.End
import Cats.NatTrans
import Cats.Limits
import Cats.I.L2_1.Defs
import Cats.II.L4_2.Defs
import Cats.III.L6_2.Defs
namespace Cats.III.L7_1
open Cats

universe u w

variable {C : Type u} [Category.{u, 0} C] {D : Type w} [Category.{w, 0} D]

/-! ## The profunctor `D(F–, G–)` -/

-- #region walk
/-- From the types alone: `w` starts with an `f a'`, and there is only one thing to do with it. -/
def lift {f g : Type → Type} [_root_.Functor f] [_root_.Functor g] {a a' b b' : Type}
    (h : a' → a) (j : b → b') (v : f a → g b) : f a' → g b' :=
  fun x =>
    let y : f a := h <$> x     -- `fmap` of f
    let z : g b := v y
    j <$> z                    -- `fmap` of g
-- #endregion

-- #region hom-via
/-- At the pair (a, b): the arrows of `D` from `F a` to `G b`. -/
def homVia (F G : Functor C D) : Prof C where
  obj x := F.obj x.1.unop ⟶ G.obj x.2
  map {x y} p := fun v => G.map p.2 ⊚ v ⊚ F.map (A := y.1.unop) (B := x.1.unop) p.1
  map_id x := by
    funext v
    show G.map (𝟙 x.2) ⊚ v ⊚ F.map (𝟙 x.1.unop) = v
    rw [F.map_id, G.map_id, Category.comp_id, Category.id_comp]
  map_comp {x y z} q p := by
    funext v
    show G.map (q.2 ⊚ p.2) ⊚ v ⊚ F.map (Category.comp (Obj := C) p.1 q.1)
       = G.map q.2 ⊚ (G.map p.2 ⊚ v ⊚ F.map p.1) ⊚ F.map q.1
    rw [F.map_comp, G.map_comp]
    simp only [Category.assoc]
-- #endregion

-- #region hom-via-check
example (F G : Functor C D) (a b : C) : (homVia F G).at a b = (F.obj a ⟶ G.obj b) := rfl

/-- `F h` in front, `G j` behind. -/
example (F G : Functor C D) {a a' b b' : C} (h : a' ⟶ a) (j : b ⟶ b') (v : F.obj a ⟶ G.obj b) :
    (homVia F G).dimap h j v = G.map j ⊚ v ⊚ F.map h := rfl

/-- With two identity functors it is the hom-functor. -/
example : homVia (Functor.id C) (Functor.id C) = homProf C := rfl
-- #endregion

/-! ## Its wedge condition is the naturality square -/

-- #region fits
/-- For one arrow `h : a ⟶ b`: the entries `t` and `s` fit exactly if the square commutes. -/
theorem fits_iff_square (F G : Functor C D) {a b : C} (h : a ⟶ b)
    (t : F.obj a ⟶ G.obj a) (s : F.obj b ⟶ G.obj b) :
    (homVia F G).rmap h t = (homVia F G).lmap h s ↔ G.map h ⊚ t = s ⊚ F.map h := by
  -- what the two lifts are, with the identities still in them
  show G.map h ⊚ t ⊚ F.map (𝟙 a) = G.map (𝟙 b) ⊚ s ⊚ F.map h ↔ _
  rw [F.map_id, G.map_id, Category.comp_id, Category.id_comp]
-- #endregion

-- #region nat-end
/-- A natural transformation is an element of the end ... -/
def natToEnd {F G : Functor C D} (τ : NatTrans F G) : End (homVia F G) :=
  ⟨τ.app, fun h => (fits_iff_square F G h _ _).mpr (τ.naturality h)⟩

/-- ... and an element of the end is a natural transformation. -/
def endToNat {F G : Functor C D} (x : End (homVia F G)) : NatTrans F G where
  app := x.1
  naturality h := (fits_iff_square F G h _ _).mp (x.2 h)

example {F G : Functor C D} (τ : NatTrans F G) : endToNat (natToEnd τ) = τ := rfl
example {F G : Functor C D} (x : End (homVia F G)) : natToEnd (endToNat x) = x := rfl
-- #endregion

-- #region projection
/-- The projection of the end to the entry at `a` is "take the component at `a`". -/
example {F G : Functor C D} (τ : NatTrans F G) (a : C) :
    (End.wedge (homVia F G)).leg a (natToEnd τ) = τ.app a := rfl
-- #endregion

/-! ## Photos and albums -/

section
open Cats.I.L2_1 (Two up)

-- #region devices
/-- `lo` is the phone, `hi` is the cloud, and the only arrow `up` is "upload". -/
inductive PhonePhoto where | p1 | p2
inductive CloudPhoto where | c1 | c2 | c3
inductive PhoneAlbum where | sea | hill | food
inductive CloudAlbum where | trip | home
deriving DecidableEq

/-- A functor out of `Two` is two types and one function. -/
def twoF (X Y : Type) (f : X → Y) : Functor Two Type where
  obj | .lo => X | .hi => Y
  map {a b} h := match a, b, h with
    | .lo, .lo, _ => fun x => x
    | .hi, .hi, _ => fun y => y
    | .lo, .hi, _ => f
    | .hi, .lo, h => h.down.elim
  map_id a := by cases a <;> rfl
  map_comp {a b c} g h := by
    cases a <;> cases b <;> cases c <;> first | rfl | exact g.down.elim | exact h.down.elim

def photos : Functor Two Type := twoF PhonePhoto CloudPhoto
  fun | .p1 => .c1 | .p2 => .c2

def albums : Functor Two Type := twoF PhoneAlbum CloudAlbum
  fun | .sea => .trip | .hill => .trip | .food => .home
-- #endregion

-- #region sorting
/-- One function for each device. -/
def onPhone : PhonePhoto → PhoneAlbum
  | .p1 => .sea | .p2 => .food
def onCloud : CloudPhoto → CloudAlbum
  | .c1 => .trip | .c2 => .home | .c3 => .trip

/-- They fit, so they are an element of the end. -/
def sorting : End (homVia photos albums) :=
  ⟨fun | .lo => onPhone | .hi => onCloud, fun {a b} h => match a, b, h with
    | .lo, .lo, _ => rfl
    | .hi, .hi, _ => rfl
    | .lo, .hi, _ => funext fun | .p1 => rfl | .p2 => rfl
    | .hi, .lo, h => h.down.elim⟩

/-- Sort photo 1 on the cloud differently, and the wedge condition fails. -/
def odd : CloudPhoto → CloudAlbum
  | .c1 => .home | .c2 => .home | .c3 => .trip

example : (homVia photos albums).rmap (a := .lo) up onPhone
        ≠ (homVia photos albums).lmap (b := .hi) up odd :=
  fun e => nomatch (congrFun e PhonePhoto.p1 : CloudAlbum.trip = CloudAlbum.home)
-- #endregion
end

/-! ## The Yoneda lemma as an end -/

open Cats.II.L4_2 (phi psi phi_psi psi_phi)

-- #region yoneda-end
/-- The profunctor under the integral sign: at (x, y), the functions from `C(a, x)` to `F y`. -/
abbrev weigh (a : C) (F : Functor C Type) : Prof C := homVia (homFrom a) F

/-- "Integrate": take the entry at `a`, and there the value at the identity. -/
def evalEnd {a : C} {F : Functor C Type} (x : End (weigh a F)) : F.obj a := x.1 a (𝟙 a)

/-- And back: `q` becomes the family that sends `h : a ⟶ x` to `F h q`. -/
def spread {a : C} {F : Functor C Type} (q : F.obj a) : End (weigh a F) := natToEnd (psi q)

theorem evalEnd_spread {a : C} {F : Functor C Type} (q : F.obj a) : evalEnd (spread q) = q :=
  phi_psi q

theorem spread_evalEnd {a : C} {F : Functor C Type} (x : End (weigh a F)) :
    spread (evalEnd x) = x :=
  congrArg natToEnd (psi_phi (endToNat x))
-- #endregion

-- #region size
/-- For the category of types, the end is a type of the higher level ... -/
example (A : Type) (F : Functor Type Type) : Type 1 := End (weigh A F)
/-- ... and what it is isomorphic to is an ordinary one. -/
example (A : Type) (F : Functor Type Type) : Type := F.obj A
-- #endregion

/-! ## Arrows into an object -/

-- #region weigh-to
/-- The integrand of the contravariant Yoneda lemma. `F` stands in the place that is turned round:
at (x, y), the functions from `C(y, b)` to `F x`. -/
def weighTo (b : C) (F : Functor (Op C) Type) : Prof C where
  obj x := (x.2 ⟶ b) → F.obj x.1
  map {x y} φ := fun v (k : y.2 ⟶ b) => F.map φ.1 (v (k ⊚ φ.2))
  map_id x := by
    funext v k
    show F.map (𝟙 x.1) (v (k ⊚ 𝟙 x.2)) = v k
    rw [Category.comp_id, F.map_id]; rfl
  map_comp {x y z} ψ φ := by
    funext v k
    show F.map (ψ.1 ⊚ φ.1) (v (k ⊚ (ψ.2 ⊚ φ.2))) = F.map ψ.1 (F.map φ.1 (v ((k ⊚ ψ.2) ⊚ φ.2)))
    rw [F.map_comp, Category.assoc]; rfl

/-- Take the entry at `b`, and there the value at the identity. -/
def evalTo {b : C} {F : Functor (Op C) Type} (x : End (weighTo b F)) : F.obj ⟨b⟩ := x.1 b (𝟙 b)

/-- And back: `q` becomes the family that sends `h : x ⟶ b` to `F h q`. -/
def spreadTo {b : C} {F : Functor (Op C) Type} (q : F.obj ⟨b⟩) : End (weighTo b F) :=
  ⟨fun a (h : a ⟶ b) => F.map (A := ⟨b⟩) (B := ⟨a⟩) h q, fun {a c} f => by
    funext (k : c ⟶ b)
    show F.map (𝟙 (⟨a⟩ : Op C)) (F.map (A := ⟨b⟩) (B := ⟨a⟩) (Category.comp (Obj := C) k f) q)
       = F.map (A := ⟨c⟩) (B := ⟨a⟩) f (F.map (A := ⟨b⟩) (B := ⟨c⟩) (Category.comp (Obj := C) k (𝟙 c)) q)
    rw [F.map_id, Category.comp_id]
    exact congrFun (F.map_comp (A := ⟨b⟩) (B := ⟨c⟩) (X := ⟨a⟩) f k) q⟩
-- #endregion

/-! ## Rules of calculation -/

-- #region map-end
/-- Replace the integrand: a natural transformation carries fitting families to fitting families. -/
def mapEnd {P Q : Prof C} (β : NatTrans P Q) (x : End P) : End Q :=
  ⟨fun a => β.app (⟨a⟩, a) (x.1 a), fun {a b} f =>
    have sq : III.L6_1.SquarePair P Q (fun c d => β.app (⟨c⟩, d)) := III.L6_1.pair_of_nat β
    calc Q.rmap f (β.app (⟨a⟩, a) (x.1 a))
        = β.app (⟨a⟩, b) (P.rmap f (x.1 a)) := (sq (𝟙 a) f _).symm
      _ = β.app (⟨a⟩, b) (P.lmap f (x.1 b)) := congrArg _ (x.2 f)
      _ = Q.lmap f (β.app (⟨b⟩, b) (x.1 b)) := sq f (𝟙 b) _⟩
-- #endregion

-- #region from-set
/-- Functions from a fixed set `S` into `P`. -/
def fromSet (S : Type) (P : Prof C) : Prof C where
  obj x := S → P.obj x
  map φ := fun t s => P.map φ (t s)
  map_id x := by funext t s; exact congrFun (P.map_id x) (t s)
  map_comp ψ φ := by funext t s; exact congrFun (P.map_comp ψ φ) (t s)

/-- "S →" may be moved out of the integral, and into it. -/
def pullOut {S : Type} {P : Prof C} (x : End (fromSet S P)) : S → End P :=
  fun s => ⟨fun a => x.1 a s, fun f => congrFun (x.2 f) s⟩

def pushIn {S : Type} {P : Prof C} (t : S → End P) : End (fromSet S P) :=
  ⟨fun a s => (t s).1 a, fun f => funext fun s => (t s).2 f⟩

example {S : Type} {P : Prof C} (x : End (fromSet S P)) : pushIn (pullOut x) = x := rfl
example {S : Type} {P : Prof C} (t : S → End P) : pullOut (pushIn t) = t := rfl
-- #endregion

-- #region both
/-- Two profunctors side by side: pairs of reasons. -/
def both (P Q : Prof C) : Prof C where
  obj x := P.obj x × Q.obj x
  map φ := fun r => (P.map φ r.1, Q.map φ r.2)
  map_id x := by funext r; exact Prod.ext (congrFun (P.map_id x) r.1) (congrFun (Q.map_id x) r.2)
  map_comp ψ φ := by
    funext r; exact Prod.ext (congrFun (P.map_comp ψ φ) r.1) (congrFun (Q.map_comp ψ φ) r.2)
-- #endregion

-- #region pointwise
/-- The product of two functors, object by object. -/
def times (G H : Functor C Type) : Functor C Type where
  obj a := G.obj a × H.obj a
  map f := fun r => (G.map f r.1, H.map f r.2)
  map_id a := by funext r; exact Prod.ext (congrFun (G.map_id a) r.1) (congrFun (H.map_id a) r.2)
  map_comp g f := by
    funext r; exact Prod.ext (congrFun (G.map_comp g f) r.1) (congrFun (H.map_comp g f) r.2)

/-- A functor with a fixed set `S` as an additional input. -/
def timesSet (S : Type) (F : Functor C Type) : Functor C Type where
  obj a := S × F.obj a
  map f := fun r => (r.1, F.map f r.2)
  map_id a := by funext r; exact Prod.ext rfl (congrFun (F.map_id a) r.2)
  map_comp g f := by funext r; exact Prod.ext rfl (congrFun (F.map_comp g f) r.2)
-- #endregion

/-! ## Equal at every object is not enough -/

section
-- #region press
/-- One object and two arrows: `false` does nothing, `true` presses the button. -/
inductive Button where | it

instance : Category Button where
  Hom _ _ := Bool
  id _ := false
  comp g f := xor g f
  id_comp f := by cases f <;> rfl
  comp_id f := by cases f <;> rfl
  assoc h g f := by cases f <;> cases g <;> cases h <;> rfl

/-- A lamp that is switched by the button, and one that is broken. -/
def lamp : Functor Button Type where
  obj _ := Bool
  map (h : Bool) := fun s => xor h s
  map_id _ := by funext s; cases s <;> rfl
  map_comp g f := by funext s; cases s <;> cases f <;> cases g <;> rfl

def broken : Functor Button Type where
  obj _ := Bool
  map _ := fun s => s
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Both have two states. The end finds none of them in the first case and both in the second. -/
theorem lamp_empty (x : End (III.L6_2.ofFunctor lamp)) : False := by
  have h : xor true (x.1 .it) = xor false (x.1 .it) := x.2 (a := .it) (b := .it) true
  cases hx : x.1 .it <;> rw [hx] at h <;> exact nomatch h

def broken_state (s : Bool) : End (III.L6_2.ofFunctor broken) := ⟨fun _ => s, fun _ => rfl⟩
-- #endregion
end

end Cats.III.L7_1
