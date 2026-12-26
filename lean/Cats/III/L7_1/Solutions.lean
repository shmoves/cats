/-
Lecture III 7.1: SOLUTIONS.

From `Cats/End.lean`:
  `End P`                      pairs `⟨x, fits⟩` with `fits f : P.rmap f (x a) = P.lmap f (x b)`
From `Cats.III.L7_1.Defs`:
  `homVia F G`                 the profunctor `D(F–, G–)`; lifting (h, j) sends `v` to `G.map j ⊚ v ⊚ F.map h`
  `fits_iff_square F G h t s`  the wedge condition for `h` holds iff `G.map h ⊚ t = s ⊚ F.map h`
  `natToEnd`, `endToNat`       between `NatTrans F G` and `End (homVia F G)`
  `mapEnd β x`                 use the natural transformation `β : P ⇒ Q` on an element of `End P`
  `fromSet S P`, `both P Q`    the profunctors `S → P(x, y)` and `P(x, y) × Q(x, y)`
  `times G H`, `timesSet S F`  the functors `a ↦ G a × H a` and `a ↦ S × F a`
  `weighTo b F`                the integrand of the contravariant Yoneda lemma
From III 6.2: `ofFunctor D` ignores its left side, and `ofFunctor_fits D f x y` says that
its wedge condition is `D.map f x = y`.
-/
import Cats.III.L7_1.Defs
namespace Cats.III.L7_1.Solutions
open Cats Cats.III.L7_1
open Cats.II.L4_2 (phi psi phi_psi psi_phi)
open Cats.III.L6_2 (constProf ofFunctor ofFunctor_fits HomEnd)

universe u w

variable {C : Type u} [Category.{u, 0} C] {D : Type w} [Category.{w, 0} D]

-- #region halves
/-- Behind: only `G` is used in the result. Say which laws remove the rest. -/
theorem rmap_via (F G : Functor C D) {a b b' : C} (j : b ⟶ b') (v : F.obj a ⟶ G.obj b) :
    (homVia F G).rmap j v = G.map j ⊚ v := by
  show G.map j ⊚ v ⊚ F.map (𝟙 a) = _
  rw [F.map_id, Category.comp_id]

/-- In front: only `F` is used. -/
theorem lmap_via (F G : Functor C D) {a a' b : C} (h : a' ⟶ a) (v : F.obj a ⟶ G.obj b) :
    (homVia F G).lmap h v = v ⊚ F.map h := by
  show G.map (𝟙 b) ⊚ v ⊚ F.map h = _
  rw [G.map_id, Category.id_comp]
-- #endregion

-- #region ident
/-- Natural transformations from the identity functor to itself are the end of the hom-functor. -/
def identToEnd (τ : NatTrans (Functor.id C) (Functor.id C)) : End (homProf C) := natToEnd τ
def endToIdent (x : End (homProf C)) : NatTrans (Functor.id C) (Functor.id C) := endToNat x

/-- On types there is only one of them. -/
theorem only_identity (τ : NatTrans (Functor.id Type) (Functor.id Type)) (A : Type) (x : A) :
    τ.app A x = x :=
  congrFun (congrFun (congrArg Subtype.val (Cats.III.L6_2.only_id (natToEnd τ))) A) x
-- #endregion

-- #region cones
/-- An element of `S`, and for each one a compatible family: a cone with apex `S`. -/
def coneToFamilies {S : Type} {G : Functor C Type} (x : End (homVia (Functor.const C S) G)) :
    S → End (ofFunctor G) :=
  fun s => ⟨fun a => x.1 a s, fun f =>
    (ofFunctor_fits G f _ _).mpr (congrFun ((fits_iff_square _ G f _ _).mp (x.2 f)) s)⟩

def familiesToCone {S : Type} {G : Functor C Type} (t : S → End (ofFunctor G)) :
    End (homVia (Functor.const C S) G) :=
  ⟨fun a s => (t s).1 a, fun f =>
    (fits_iff_square _ G f _ _).mpr (funext fun s => (ofFunctor_fits G f _ _).mp ((t s).2 f))⟩
-- #endregion

-- #region split
/-- A family of pairs that fits is a pair of families that fit. -/
def split {P Q : Prof C} (x : End (both P Q)) : End P × End Q :=
  (⟨fun a => (x.1 a).1, fun f => congrArg Prod.fst (x.2 f)⟩,
   ⟨fun a => (x.1 a).2, fun f => congrArg Prod.snd (x.2 f)⟩)

def join {P Q : Prof C} (p : End P × End Q) : End (both P Q) :=
  ⟨fun a => (p.1.1 a, p.2.1 a), fun f => Prod.ext (p.1.2 f) (p.2.2 f)⟩

theorem join_split {P Q : Prof C} (x : End (both P Q)) : join (split x) = x := rfl
theorem split_join {P Q : Prof C} (p : End P × End Q) : split (join p) = p := rfl
-- #endregion

-- #region into_product
/-- Under the integral sign: a function into a product is a pair of functions. -/
def unpair (F G H : Functor C Type) :
    NatTrans (homVia F (times G H)) (both (homVia F G) (homVia F H)) where
  app _ v := (fun x => (v x).1, fun x => (v x).2)
  naturality _ := rfl

/-- `[C, Set](F, G × H)` to `[C, Set](F, G) × [C, Set](F, H)`, by the calculation of the text. -/
def intoProduct {F G H : Functor C Type} (τ : NatTrans F (times G H)) :
    NatTrans F G × NatTrans F H :=
  let p := split (mapEnd (unpair F G H) (natToEnd τ))
  (endToNat p.1, endToNat p.2)

/-- It is what one expects: compose with the projections. -/
theorem intoProduct_app {F G H : Functor C Type} (τ : NatTrans F (times G H)) (a : C)
    (x : F.obj a) : (intoProduct τ).1.app a x = (τ.app a x).1 := rfl
-- #endregion

-- #region request
/-- A handler for every `x` that gets a request `s` and a callback `a → x` ... -/
def answer {S : Type} {a : C} {F : Functor C Type} (τ : NatTrans (timesSet S (homFrom a)) F) :
    S → F.obj a :=
  fun s => τ.app a (s, 𝟙 a)

/-- ... is a function from requests to `F a`. -/
def handler {S : Type} {a : C} {F : Functor C Type} (t : S → F.obj a) :
    NatTrans (timesSet S (homFrom a)) F where
  app x := fun r => F.map r.2 (t r.1)
  naturality {x y} g := by
    funext (r : S × (a ⟶ x))
    exact (congrFun (F.map_comp g r.2) (t r.1)).symm

theorem answer_handler {S : Type} {a : C} {F : Functor C Type} (t : S → F.obj a) :
    answer (handler t) = t := by
  funext s
  exact congrFun (F.map_id a) (t s)

theorem handler_answer {S : Type} {a : C} {F : Functor C Type}
    (τ : NatTrans (timesSet S (homFrom a)) F) : handler (answer τ) = τ := by
  apply NatTrans.ext
  intro x
  funext (r : S × (a ⟶ x))
  calc F.map r.2 (τ.app a (r.1, 𝟙 a))
      = τ.app x (r.1, r.2 ⊚ 𝟙 a) := congrFun (τ.naturality r.2) (r.1, 𝟙 a)
    _ = τ.app x r                := congrArg (fun k => τ.app x (r.1, k)) (Category.comp_id r.2)
-- #endregion

-- #region contra
/-- The entry at `b`, at the identity, decides the others. -/
theorem evalTo_decides {b : C} {F : Functor (Op C) Type} (x : End (weighTo b F)) {a : C}
    (h : a ⟶ b) : x.1 a h = F.map (A := ⟨b⟩) (B := ⟨a⟩) h (evalTo x) := by
  -- the wedge condition for `h`, at the identity of `b`
  have fit : F.map (𝟙 (⟨a⟩ : Op C)) (x.1 a (𝟙 b ⊚ h)) = F.map (A := ⟨b⟩) (B := ⟨a⟩) h (x.1 b (𝟙 b ⊚ 𝟙 b)) :=
    congrFun (x.2 h) (𝟙 b)
  rw [F.map_id, Category.id_comp, Category.id_comp] at fit
  exact fit

theorem evalTo_spreadTo {b : C} {F : Functor (Op C) Type} (q : F.obj ⟨b⟩) :
    evalTo (spreadTo q) = q := congrFun (F.map_id ⟨b⟩) q
-- #endregion

-- #region order
/-- Between orders the end is a statement: "`F a ≤ G a` for all `a`". The squares cost nothing. -/
theorem order_end (one : ∀ {x y : D} (p q : x ⟶ y), p = q) (F G : Functor C D) :
    Nonempty (End (homVia F G)) ↔ Nonempty ((a : C) → (F.obj a ⟶ G.obj a)) :=
  ⟨fun ⟨x⟩ => ⟨x.1⟩, fun ⟨t⟩ => ⟨⟨t, fun _ => one _ _⟩⟩⟩
-- #endregion

end Cats.III.L7_1.Solutions
