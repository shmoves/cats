/-
Lecture III 7.1: EXERCISES. Replace each `sorry` with a proof or a definition.

Open the `lean/` folder in VS Code (with the Lean 4 extension), or run `lake build` in it.
A finished exercise makes the "declaration uses `sorry`" warning disappear.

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
namespace Cats.III.L7_1.Exercises
open Cats Cats.III.L7_1
open Cats.II.L4_2 (phi psi phi_psi psi_phi)
open Cats.III.L6_2 (constProf ofFunctor ofFunctor_fits HomEnd)

universe u w

variable {C : Type u} [Category.{u, 0} C] {D : Type w} [Category.{w, 0} D]

-- #region halves
/-- Behind: only `G` is used in the result. Say which laws remove the rest. -/
theorem rmap_via (F G : Functor C D) {a b b' : C} (j : b ⟶ b') (v : F.obj a ⟶ G.obj b) :
    (homVia F G).rmap j v = G.map j ⊚ v := sorry

/-- In front: only `F` is used. -/
theorem lmap_via (F G : Functor C D) {a a' b : C} (h : a' ⟶ a) (v : F.obj a ⟶ G.obj b) :
    (homVia F G).lmap h v = v ⊚ F.map h := sorry
-- #endregion

-- #region ident
/-- Natural transformations from the identity functor to itself are the end of the hom-functor. -/
def identToEnd (τ : NatTrans (Functor.id C) (Functor.id C)) : End (homProf C) := sorry

def endToIdent (x : End (homProf C)) : NatTrans (Functor.id C) (Functor.id C) := sorry

/-- On types there is only one of them. -/
theorem only_identity (τ : NatTrans (Functor.id Type) (Functor.id Type)) (A : Type) (x : A) :
    τ.app A x = x := sorry
-- #endregion

-- #region cones
/-- An element of `S`, and for each one a compatible family: a cone with apex `S`. -/
def coneToFamilies {S : Type} {G : Functor C Type} (x : End (homVia (Functor.const C S) G)) :
    S → End (ofFunctor G) := sorry

def familiesToCone {S : Type} {G : Functor C Type} (t : S → End (ofFunctor G)) :
    End (homVia (Functor.const C S) G) := sorry
-- #endregion

-- #region split
/-- A family of pairs that fits is a pair of families that fit. -/
def split {P Q : Prof C} (x : End (both P Q)) : End P × End Q := sorry

def join {P Q : Prof C} (p : End P × End Q) : End (both P Q) := sorry

theorem join_split {P Q : Prof C} (x : End (both P Q)) : join (split x) = x := sorry

theorem split_join {P Q : Prof C} (p : End P × End Q) : split (join p) = p := sorry
-- #endregion

-- #region into_product
/-- Under the integral sign: a function into a product is a pair of functions. -/
def unpair (F G H : Functor C Type) :
    NatTrans (homVia F (times G H)) (both (homVia F G) (homVia F H)) where
  app _ v := (fun x => (v x).1, fun x => (v x).2)
  naturality _ := rfl

/-- `[C, Set](F, G × H)` to `[C, Set](F, G) × [C, Set](F, H)`, by the calculation of the text. -/
def intoProduct {F G H : Functor C Type} (τ : NatTrans F (times G H)) :
    NatTrans F G × NatTrans F H := sorry

/-- It is what one expects: compose with the projections. -/
theorem intoProduct_app {F G H : Functor C Type} (τ : NatTrans F (times G H)) (a : C)
    (x : F.obj a) : (intoProduct τ).1.app a x = (τ.app a x).1 := sorry
-- #endregion

-- #region request
/-- A handler for every `x` that gets a request `s` and a callback `a → x` ... -/
def answer {S : Type} {a : C} {F : Functor C Type} (τ : NatTrans (timesSet S (homFrom a)) F) :
    S → F.obj a := sorry

/-- ... is a function from requests to `F a`. -/
def handler {S : Type} {a : C} {F : Functor C Type} (t : S → F.obj a) :
    NatTrans (timesSet S (homFrom a)) F := sorry

theorem answer_handler {S : Type} {a : C} {F : Functor C Type} (t : S → F.obj a) :
    answer (handler t) = t := sorry

theorem handler_answer {S : Type} {a : C} {F : Functor C Type}
    (τ : NatTrans (timesSet S (homFrom a)) F) : handler (answer τ) = τ := sorry
-- #endregion

-- #region contra
/-- The entry at `b`, at the identity, decides the others. -/
theorem evalTo_decides {b : C} {F : Functor (Op C) Type} (x : End (weighTo b F)) {a : C}
    (h : a ⟶ b) : x.1 a h = F.map (A := ⟨b⟩) (B := ⟨a⟩) h (evalTo x) := sorry

theorem evalTo_spreadTo {b : C} {F : Functor (Op C) Type} (q : F.obj ⟨b⟩) :
    evalTo (spreadTo q) = q := sorry
-- #endregion

-- #region order
/-- Between orders the end is a statement: "`F a ≤ G a` for all `a`". The squares cost nothing. -/
theorem order_end (one : ∀ {x y : D} (p q : x ⟶ y), p = q) (F G : Functor C D) :
    Nonempty (End (homVia F G)) ↔ Nonempty ((a : C) → (F.obj a ⟶ G.obj a)) := sorry
-- #endregion

end Cats.III.L7_1.Exercises
