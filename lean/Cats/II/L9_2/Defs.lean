/-
Lecture II 9.2: Lenses, categorically. Definitions used by the chapter and the exercises.
`Algebra`, `Coalgebra` and `ComonadOn` are in `Cats/Algebra.lean`, the store comonad is in
`Cats/II/L7_2`, lenses and their laws are in `Cats/II/L9_1`, the Yoneda lemma is in `Cats/II/L4_2`.
-/
import Cats.II.L7_2.Defs
import Cats.II.L9_1.Defs
import Cats.II.L4_2.Defs
namespace Cats.II.L9_2
open Cats
open Cats.I.L10_1 (MonadOn listMonad listJoin)
open Cats.II.L6_1 (times power)
open Cats.II.L7_2 (storeComonad)
open Cats.II.L9_1 (Lens Store storeF here answer VL PLens)
open Cats.II.L4_2 (psi phi phi_psi psi_phi)

universe u v

/-! ## Algebras of a monad, only for comparison -/

section
variable {C : Type u} [Category.{u, v} C]

-- #region monad-algebra
/-- When does an algebra of the functor `T` fit the monad on `T`? Two laws. -/
structure IsAlgebra {T : Functor C C} (m : MonadOn T) (a : Algebra T) : Prop where
  unit : a.act ⊚ (m.η.app a.carrier : a.carrier ⟶ T.obj a.carrier) = 𝟙 a.carrier
  mult : a.act ⊚ (m.μ.app a.carrier : T.obj (T.obj a.carrier) ⟶ T.obj a.carrier) = a.act ⊚ T.map a.act
-- #endregion

-- #region comonad-coalgebra
/-- When does a coalgebra of the functor `W` fit the comonad on `W`?
    The same two laws, turned round. -/
structure IsCoalgebra {W : Functor C C} (w : ComonadOn W) (c : Coalgebra W) : Prop where
  counit : (w.extract.app c.carrier : W.obj c.carrier ⟶ c.carrier) ⊚ c.coact = 𝟙 c.carrier
  comult : (w.duplicate.app c.carrier : W.obj c.carrier ⟶ W.obj (W.obj c.carrier)) ⊚ c.coact
             = W.map c.coact ⊚ c.coact
-- #endregion
end

-- #region list-algebras
abbrev listM : MonadOn listMonad.functor := listMonad.toMonadOn

/-- Evaluate a list by adding, or by subtracting from the right:
    `[5, 3, 1] ↦ 5 - (3 - (1 - 0))`. -/
def total : List Int → Int := List.foldr (· + ·) 0
def minus : List Int → Int := List.foldr (· - ·) 0

theorem total_append (xs ys : List Int) : total (xs ++ ys) = total xs + total ys := by
  induction xs with
  | nil => exact (Int.zero_add _).symm
  | cons x xs ih =>
    show x + total (xs ++ ys) = (x + total xs) + total ys
    rw [ih, Int.add_assoc]

/-- Adding fits the list monad … -/
theorem total_fits : IsAlgebra listM ⟨Int, total⟩ where
  unit := by funext x; exact Int.add_zero x                     -- the sum of [x] is x
  mult := by
    funext (xss : List (List Int))                              -- flatten and add = add, and add
    show total (listJoin xss) = total (xss.map total)
    induction xss with
    | nil => rfl
    | cons xs xss ih =>
      show total (xs ++ listJoin xss) = total xs + total (xss.map total)
      rw [total_append, ih]

/-- … and subtracting does not, although it is an algebra of the functor. -/
theorem minus_fits_not : ¬ IsAlgebra listM ⟨Int, minus⟩ := fun h =>
  absurd (congrFun h.mult [[5, 3], [1]]) (by decide)            -- 3 on one way, 1 on the other
-- #endregion

/-! ## A lens is a coalgebra of the store comonad -/

-- #region store-w
/-- The comonad of II 7.2, for the functor `X ↦ (A → X) × A`. It is the same functor as in II 9.1. -/
def storeW (A : Type) : ComonadOn (storeF A) := storeComonad A

variable {S A X : Type}
example (u : A → X) (a : A) : (storeW A).extract.app X (u, a) = u a := rfl
example (u : A → X) (a : A) : (storeW A).duplicate.app X (u, a) = (fun b => (u, b), a) := rfl
-- #endregion

-- #region lens-coalgebra
/-- `get` and `set`, tupled into one arrow `S ⟶ Store A S`. -/
def asCoalgebra {S A : Type} (l : Lens S A) : Coalgebra (storeF A) := ⟨S, l.toStore⟩
-- #endregion

-- #region counit-is-getput
/-- The counit law is GetPut. -/
theorem counit_iff {S A : Type} (l : Lens S A) :
    ((storeW A).extract.app S : Store A S → S) ∘ l.toStore = id ↔ l.GetPut :=
  ⟨fun h s => congrFun h s, fun h => funext h⟩
-- #endregion

-- #region comult-is-two
/-- The comultiplication law is PutGet and PutPut together. -/
theorem comult_iff {S A : Type} (l : Lens S A) :
    ((storeW A).duplicate.app S : Store A S → Store A (Store A S)) ∘ l.toStore
        = (storeF A).map (A := S) (B := Store A S) l.toStore ∘ l.toStore
      ↔ l.PutGet ∧ l.PutPut := by
  -- both sides at `s`, computed
  have left  (s : S) : (storeW A).duplicate.app S (l.toStore s) = (fun a => (l.set s, a), l.get s) := rfl
  have right (s : S) : (storeF A).map (A := S) (B := Store A S) l.toStore (l.toStore s)
      = (fun a => (l.set (l.set s a), l.get (l.set s a)), l.get s) := rfl
  constructor
  · intro h
    -- read the two big tables at `a`: two small stores are equal
    have small (s : S) (a : A) : (l.set s, a) = (l.set (l.set s a), l.get (l.set s a)) :=
      congrFun (congrArg Prod.fst (congrFun h s)) a
    exact ⟨fun s a   => (congrArg Prod.snd (small s a)).symm,              -- their positions
           fun s a b => (congrFun (congrArg Prod.fst (small s a)) b).symm⟩ -- their tables, at `b`
  · intro ⟨putGet, putPut⟩
    funext s
    have tables : (fun a => (l.set s, a)) = fun a => (l.set (l.set s a), l.get (l.set s a)) := by
      funext a
      rw [putGet s a, show l.set (l.set s a) = l.set s from funext (putPut s a)]
    exact Prod.ext tables rfl          -- the outer positions agree anyway
-- #endregion

-- #region lens-iff
/-- A lens is lawful exactly if it is a coalgebra of the store comonad. -/
theorem lawful_iff {S A : Type} (l : Lens S A) :
    l.Lawful ↔ IsCoalgebra (storeW A) (asCoalgebra l) :=
  ⟨fun h => ⟨(counit_iff l).mpr h.getPut, (comult_iff l).mpr ⟨h.putGet, h.putPut⟩⟩,
   fun h => ⟨(counit_iff l).mp h.counit, ((comult_iff l).mp h.comult).1, ((comult_iff l).mp h.comult).2⟩⟩
-- #endregion

-- #region wrong-lenses
open Cats.II.L9_1 (emailL volumeL textL emailL_only_getPut_fails volumeL_only_putGet_fails
  textL_only_putPut_fails)

/-- The three wrong lenses of II 9.1. The first one breaks the counit law … -/
example : ¬ ((storeW String).extract.app _ : Store String _ → _) ∘ emailL.toStore = id :=
  fun h => emailL_only_getPut_fails.1 ((counit_iff emailL).mp h)

/-- … and the other two break the other law. None of them is a coalgebra of the comonad. -/
example : ¬ IsCoalgebra (storeW Nat) (asCoalgebra volumeL) :=
  fun h => volumeL_only_putGet_fails.2.1 ((comult_iff volumeL).mp h.comult).1
example : ¬ IsCoalgebra (storeW String) (asCoalgebra textL) :=
  fun h => textL_only_putPut_fails.2.2 ((comult_iff textL).mp h.comult).2
-- #endregion

/-! ## Every `W X` is a coalgebra -/

section
variable {C : Type u} [Category.{u, v} C] {W : Functor C C}

-- #region cofree
/-- The cofree coalgebra: the carrier is `W X`, the arrow is `δ`.
    Its two laws are laws of the comonad. -/
def cofree (w : ComonadOn W) (X : C) : Coalgebra W := ⟨W.obj X, w.duplicate.app X⟩

theorem cofree_fits (w : ComonadOn W) (X : C) : IsCoalgebra w (cofree w X) where
  counit := w.counit_left X
  comult := w.coassoc X
-- #endregion
end

-- #region position-lens
/-- For the store comonad this is a lens: the part of a store is its position. -/
def positionL (A X : Type) : Lens (Store A X) A where
  get w   := w.2
  set w a := (w.1, a)

example (A X : Type) : asCoalgebra (positionL A X) = cofree (storeW A) X := rfl

theorem positionL_lawful (A X : Type) : (positionL A X).Lawful :=
  (lawful_iff _).mpr (cofree_fits (storeW A) X)
-- #endregion

/-! ## The way to the van Laarhoven form -/

-- #region store-lemma
/-- Currying and the Yoneda lemma: a function `k : A → F A` is a transformation `Store A ⇒ F`. -/
def transform {A : Type} (F : Functor Type Type) (k : A → F.obj A) : NatTrans (storeF A) F where
  app X := fun (u, a) => (psi (F := F) (k a)).app X u        -- `psi q` sends `u` to `F u q`
  naturality {X Y} f := by
    funext (u, a)
    exact congrFun ((psi (F := F) (k a)).naturality f) u

/-- And back: ask with the store that hides nothing, the identity table with position `a`. -/
def ask {A : Type} {F : Functor Type Type} (β : NatTrans (storeF A) F) : A → F.obj A :=
  fun a => β.app A (here a)

theorem ask_transform {A : Type} (F : Functor Type Type) (k : A → F.obj A) : ask (transform F k) = k := by
  funext a
  exact phi_psi (F := F) (k a)

theorem transform_ask {A : Type} {F : Functor Type Type} (β : NatTrans (storeF A) F) :
    transform F (ask β) = β := by
  apply NatTrans.ext; intro X; funext (u, a)
  -- for a fixed `a`, `u ↦ β (u, a)` is a transformation out of the hom-functor of `A`
  let βa : NatTrans (homFrom A) F :=
    { app := fun Y u => β.app Y (u, a)
      naturality := fun f => funext fun u => congrFun (β.naturality f) (u, a) }
  exact congrFun (congrArg (fun α => α.app X) (psi_phi βa)) u
-- #endregion

example {A : Type} (F : Functor Type Type) (k : A → F.obj A) : transform F k = answer F k := rfl

-- #region first-half
/-- From form 2 to form 3. A lens from `S` to `A` is a transformation `Store S ⇒ Store A`. -/
def toNat {S A : Type} (l : Lens S A) : NatTrans (storeF S) (storeF A) :=
  transform (storeF A) l.toStore

example {S A X : Type} (l : Lens S A) (u : S → X) (s : S) :
    (toNat l).app X (u, s) = (fun a => u (l.set s a), l.get s) := rfl
-- #endregion

-- #region uniform
/-- A way to turn transformations out of `P` into transformations out of `Q`,
    for all functors `F` alike. -/
structure Uniform (P Q : Functor Type Type) where
  run : (F : Functor Type Type) → NatTrans P F → NatTrans Q F
  natural : ∀ {F G : Functor Type Type} (α : NatTrans F G) (β : NatTrans P F),
    run G (α.vcomp β) = α.vcomp (run F β)
-- #endregion

-- #region embedding
/-- From form 3 to form 4: do `θ` first.
    This is the embedding with arrows out, for the category of functors. -/
def before {P Q : Functor Type Type} (θ : NatTrans Q P) : Uniform P Q where
  run _ β := β.vcomp θ
  natural α β := Category.assoc (Obj := Functor Type Type) α β θ

/-- And back: ask with `F = P` and the identity. -/
def atId {P Q : Functor Type Type} (U : Uniform P Q) : NatTrans Q P := U.run P (NatTrans.id P)

theorem atId_before {P Q : Functor Type Type} (θ : NatTrans Q P) : atId (before θ) = θ :=
  Category.id_comp (Obj := Functor Type Type) θ

theorem before_atId {P Q : Functor Type Type} (U : Uniform P Q) (F : Functor Type Type)
    (β : NatTrans P F) : (before (atId U)).run F β = U.run F β :=
  calc β.vcomp (U.run P (NatTrans.id P))
    _ = U.run F (β.vcomp (NatTrans.id P)) := (U.natural β _).symm        -- `U` is natural in `F`
    _ = U.run F β := congrArg (U.run F) (Category.comp_id (Obj := Functor Type Type) β)
-- #endregion

-- #region last-step
/-- `k`, and then a conversion `α` of the results, gives the transformation of `k`, and then `α`. -/
theorem transform_natural {A : Type} {F G : Functor Type Type} (α : NatTrans F G) (k : A → F.obj A) :
    transform G (fun a => α.app A (k a)) = α.vcomp (transform F k) := by
  apply NatTrans.ext; intro X; funext (u, a)
  exact congrFun (α.naturality u) (k a)

/-- From form 4 to form 5: replace transformations by functions on both sides,
    with the store lemma. -/
def Uniform.toVL {S A : Type} (U : Uniform (storeF A) (storeF S)) : VL S A where
  run F k := ask (U.run F (transform F k))
  natural {F G} α k s := by
    show α.app S ((U.run F (transform F k)).app S (here s)) = _
    rw [transform_natural, U.natural]
    rfl

def ofVL {S A : Type} (v : VL S A) : Uniform (storeF A) (storeF S) where
  run F β := transform F (v.run F (ask β))
  natural {F G} α β := by
    rw [← transform_natural]
    exact congrArg (transform G) (funext fun s => (v.natural α (ask β) s).symm)
-- #endregion

-- #region arrived
/-- All steps in a row give the formula of II 9.1. Nothing is left to prove. -/
theorem arrived {S A : Type} (l : Lens S A) (F : Functor Type Type) (k : A → F.obj A) (s : S) :
    (before (toNat l)).toVL.run F k s = F.map (l.set s) (k (l.get s)) := rfl
-- #endregion

-- #region back-again
/-- And all steps backwards, from a van Laarhoven lens to `S → Store A S`. -/
def back {S A : Type} (v : VL S A) : S → Store A S := ask (atId (ofVL v))

example {S A : Type} (v : VL S A) (s : S) : back v s = v.run (storeF A) (ask (NatTrans.id _)) s := rfl

theorem back_arrived {S A : Type} (l : Lens S A) : back (before (toNat l)).toVL = l.toStore := rfl

theorem arrived_back {S A : Type} (v : VL S A) (F : Functor Type Type) (k : A → F.obj A) (s : S) :
    (before (transform (storeF A) (back v))).toVL.run F k s = v.run F k s := by
  -- undo the steps one after the other
  show ask ((before (transform (storeF A) (ask (atId (ofVL v))))).run F (transform F k)) s = _
  rw [transform_ask, before_atId]
  show ask (transform F (v.run F (ask (transform F k)))) s = _
  rw [ask_transform, ask_transform]
-- #endregion

/-! ## Composition -/

-- #region compose
/-- As transformations, lenses compose like arrows of any category. -/
theorem toNat_comp {S A B : Type} (l : Lens S A) (m : Lens A B) :
    toNat (l.comp m) = (toNat m).vcomp (toNat l) := rfl

/-- The embedding turns the order round:
    "first `θ`, then `η`" becomes `before θ` after `before η`. -/
theorem before_comp {P Q R : Functor Type Type} (η : NatTrans Q P) (θ : NatTrans R Q)
    (F : Functor Type Type) (β : NatTrans P F) :
    (before (η.vcomp θ)).run F β = (before θ).run F ((before η).run F β) := rfl

/-- Both together: composing lenses is composing functions. -/
theorem vl_comp {S A B : Type} (l : Lens S A) (m : Lens A B) (F : Functor Type Type) :
    (before (toNat (l.comp m))).toVL.run F
      = (before (toNat l)).toVL.run F ∘ (before (toNat m)).toVL.run F := by
  funext k
  show ask (((transform F k).vcomp (toNat m)).vcomp (toNat l))
    = ask ((transform F (ask ((transform F k).vcomp (toNat m)))).vcomp (toNat l))
  rw [transform_ask]
-- #endregion

/-! ## What becomes of the laws -/

-- #region morphism
/-- A transformation between the functors of two comonads that respects `ε` and `δ`. -/
structure IsMorphism {V W : Functor Type Type} (v : ComonadOn V) (w : ComonadOn W) (θ : NatTrans V W) :
    Prop where
  extract   : ∀ X (x : V.obj X), w.extract.app X (θ.app X x) = v.extract.app X x
  duplicate : ∀ X (x : V.obj X),
    w.duplicate.app X (θ.app X x)
      = W.map (A := V.obj X) (B := W.obj X) (θ.app X) (θ.app (V.obj X) (v.duplicate.app X x))
-- #endregion

-- #region lawful-morphism
theorem lawful_iff_morphism {S A : Type} (l : Lens S A) :
    l.Lawful ↔ IsMorphism (storeW S) (storeW A) (toNat l) := by
  constructor
  · intro h
    refine ⟨fun X (u, s) => congrArg u (h.getPut s), fun X (u, s) => ?_⟩
    show ((fun a => (fun b => u (l.set s b), a), l.get s) : Store A (Store A X))
      = (fun a => (fun b => u (l.set (l.set s a) b), l.get (l.set s a)), l.get s)
    -- at each place `a`: equal tables by PutPut, equal positions by PutGet
    exact Prod.ext (funext fun a =>
      Prod.ext (funext fun b => congrArg u (h.putPut s a b).symm) (h.putGet s a).symm) rfl
  · intro h
    -- at the store `here s`, with the identity as table, these are the coalgebra laws
    have small (s : S) (a : A) : (l.set s, a) = (l.set (l.set s a), l.get (l.set s a)) :=
      congrFun (congrArg Prod.fst (h.duplicate S (here s))) a
    exact ⟨fun s     => h.extract S (here s),
           fun s a   => (congrArg Prod.snd (small s a)).symm,
           fun s a b => (congrFun (congrArg Prod.fst (small s a)) b).symm⟩
-- #endregion

/-! ## The store as a left adjoint -/

-- #region istore
/-- A store whose table is indexed by `B` and whose position is an `A`. -/
def IStore (A B X : Type) : Type := (B → X) × A

def istoreF (A B : Type) : Functor Type Type where
  obj X := IStore A B X
  map f := fun (u, a) => (fun b => f (u b), a)
  map_id _ := rfl
  map_comp _ _ := rfl

example (A : Type) : istoreF A A = storeF A := rfl
-- #endregion

-- #region store-adjunction
/-- `A ↦ IStore A B`. A function on positions gives a transformation. -/
def storesOver (B : Type) : Functor Type (Functor Type Type) where
  obj A := istoreF A B
  map f := { app := fun _ => fun (u, a) => (u, f a), naturality := fun _ => rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `F ↦ F B`: look at a functor at one type. -/
def evalAt (B : Type) : Functor (Functor Type Type) Type where
  obj F := F.obj B
  map α := α.app B
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The Yoneda lemma with a position, as an adjunction. -/
def storeAdj (B : Type) : Adjunction (storesOver B) (evalAt B) where
  unit :=                            -- the table that hides nothing
    { app := fun A => fun (a : A) => ((fun b => b, a) : IStore A B B)
      naturality := fun _ => rfl }
  counit :=                          -- map the table over what the position holds
    { app := fun F =>
        { app := fun X => fun ((u, q) : IStore (F.obj B) B X) => F.map u q
          naturality := fun f => by
            funext (u, q)
            exact (congrFun (F.map_comp f u) q).symm }
      naturality := fun {F G} α => by
        apply NatTrans.ext; intro X; funext (u, q)
        exact (congrFun (α.naturality u) q).symm }
  triangle_left A := by
    apply NatTrans.ext; intro X; rfl
  triangle_right F := by
    funext q
    exact congrFun (F.map_id B) q
-- #endregion

/-! ## For the exercises -/

-- #region env
/-- The environment comonad of II 7.1, on the functor `X ↦ X × E`. -/
def envW (E : Type) : ComonadOn (times E) where
  extract   := { app := fun _ => fun (x, _) => x,      naturality := fun _ => rfl }
  duplicate := { app := fun _ => fun (x, e) => ((x, e), e), naturality := fun _ => rfl }
  counit_left _ := rfl
  counit_right _ := rfl
  coassoc _ := rfl

/-- The stream comonad: `ε` reads place 0, `δ` moves the start. -/
def streamW : ComonadOn (power Nat) where
  extract   := { app := fun _ => fun v => v 0,           naturality := fun _ => rfl }
  duplicate := { app := fun _ => fun v n m => v (n + m), naturality := fun _ => rfl }
  counit_left _  := by funext v m; exact congrArg v (Nat.zero_add m)
  counit_right _ := rfl
  coassoc _ := by funext v k n m; exact congrArg v (Nat.add_assoc k n m)
-- #endregion

-- #region read-entry
/-- Two questions to a store, as transformations: where is the position, and what is the entry at `b`? -/
def position (A : Type) : NatTrans (storeF A) (L9_1.constF A) where
  app _ := fun (_, a) => a
  naturality _ := rfl

def entry {A : Type} (b : A) : NatTrans (storeF A) L9_1.idF where
  app _ := fun (u, _) => u b
  naturality _ := rfl
-- #endregion

-- #region pvl
/-- The van Laarhoven form with four types: the part `A` becomes a `B`, and the whole `S` a `T`. -/
structure PVL (S T A B : Type) where
  run : (F : Functor Type Type) → (A → F.obj B) → S → F.obj T
  natural : ∀ {F G : Functor Type Type} (α : NatTrans F G) (k : A → F.obj B) (s : S),
    α.app T (run F k s) = run G (fun a => α.app B (k a)) s
-- #endregion

end Cats.II.L9_2
