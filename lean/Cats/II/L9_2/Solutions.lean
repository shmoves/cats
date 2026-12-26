/-
Lecture II 9.2: SOLUTIONS.
-/
import Cats.II.L9_2.Defs
namespace Cats.II.L9_2.Solutions
open Cats Cats.II.L9_2
open Cats.I.L10_1 (MonadOn listMonad listJoin)
open Cats.II.L7_2 (eps del eps_nat del_nat map_eps_del)
open Cats.II.L9_1 (Lens Store storeF here VL PLens constF idF)

universe u v

/-! ### Structures that fit -/

-- #region monoid_of_algebra
theorem unit_mul {M : Type} (α : List M → M) (h : IsAlgebra listM ⟨M, α⟩) (x : M) :
    α [α [], x] = x :=
  have one (y : M) : α [y] = y := congrFun h.unit y
  have flat (xss : List (List M)) : α (listJoin xss) = α (xss.map α) := congrFun h.mult xss
  calc α [α [], x]
    _ = α [α [], α [x]]        := by rw [one]
    _ = α (listJoin [[], [x]]) := (flat [[], [x]]).symm
    _ = α [x]                  := rfl
    _ = x                      := one x

theorem mul_assoc {M : Type} (α : List M → M) (h : IsAlgebra listM ⟨M, α⟩) (x y z : M) :
    α [α [x, y], z] = α [x, α [y, z]] :=
  have one (y : M) : α [y] = y := congrFun h.unit y
  have flat (xss : List (List M)) : α (listJoin xss) = α (xss.map α) := congrFun h.mult xss
  calc α [α [x, y], z]
    _ = α [α [x, y], α [z]] := by rw [one z]
    _ = α [x, y, z]         := (flat [[x, y], [z]]).symm
    _ = α [α [x], α [y, z]] := flat [[x], [y, z]]
    _ = α [x, α [y, z]]     := by rw [one x]
-- #endregion

-- #region labels
/-- A coalgebra of the environment comonad is a function to `E`: every `x` has a label. -/
theorem labels {X E : Type} (γ : X → X × E) :
    IsCoalgebra (envW E) ⟨X, γ⟩ ↔ ∀ x, (γ x).1 = x := by
  constructor
  · intro h x
    exact congrFun h.counit x
  · intro h
    refine ⟨funext h, ?_⟩
    funext x
    show ((γ x, (γ x).2) : (X × E) × E) = (γ (γ x).1, (γ x).2)
    rw [h x]
-- #endregion

-- #region streams
/-- In a coalgebra of the stream comonad, one step `f` decides the whole stream. -/
theorem streams {X : Type} (γ : X → (Nat → X)) (h : IsCoalgebra streamW ⟨X, γ⟩) (x : X) (n : Nat) :
    γ x (n + 1) = γ (γ x n) 1 := by
  -- the comultiplication law at `x`, place `n`, place `1`
  exact congrFun (congrFun (congrFun h.comult x) n) 1
-- #endregion

/-! ### Lenses as coalgebras -/

-- #region homs
/-- A homomorphism from `(S, look)` to `(T, look')` keeps the part and respects writing. -/
theorem homs {S T A : Type} (l : Lens S A) (m : Lens T A) (h : S → T) :
    (m.toStore ∘ h = (storeF A).map (A := S) (B := T) h ∘ l.toStore)
      ↔ (∀ s, m.get (h s) = l.get s) ∧ (∀ s a, m.set (h s) a = h (l.set s a)) := by
  constructor
  · intro e
    exact ⟨fun s => congrArg Prod.snd (congrFun e s),
           fun s a => congrFun (congrArg Prod.fst (congrFun e s)) a⟩
  · intro ⟨hg, hs⟩
    funext s
    exact Prod.ext (funext (hs s)) (hg s)
-- #endregion

section
variable {C : Type u} [Category.{u, v} C] {W : Functor C C}

-- #region cofree_adjunction
/-- From an arrow of `C` to a homomorphism into the cofree coalgebra:
    look around, then use `f` everywhere. -/
def toCofree (w : ComonadOn W) (X Y : C) (γ : X ⟶ W.obj X) (hc : IsCoalgebra w ⟨X, γ⟩) (f : X ⟶ Y) :
    Coalgebra.Hom ⟨X, γ⟩ (cofree w Y) where
  arrow := W.map f ⊚ γ
  comm :=
    have law : del w X ⊚ γ = W.map γ ⊚ γ := hc.comult
    calc del w Y ⊚ (W.map f ⊚ γ)
      _ = (del w Y ⊚ W.map f) ⊚ γ         := (Category.assoc _ _ _).symm
      _ = (W.map (W.map f) ⊚ del w X) ⊚ γ := by rw [del_nat]
      _ = W.map (W.map f) ⊚ (del w X ⊚ γ) := Category.assoc _ _ _
      _ = W.map (W.map f) ⊚ (W.map γ ⊚ γ) := by rw [law]
      _ = (W.map (W.map f) ⊚ W.map γ) ⊚ γ := (Category.assoc _ _ _).symm
      _ = W.map (W.map f ⊚ γ) ⊚ γ         := by rw [W.map_comp]

/-- And back: do `h`, then look only at the focus. -/
def fromCofree (w : ComonadOn W) (X Y : C) (h : X ⟶ W.obj Y) : X ⟶ Y := eps w Y ⊚ h

/-- Arrow, homomorphism, arrow. The counit law of `γ` is needed. -/
theorem from_to (w : ComonadOn W) (X Y : C) (γ : X ⟶ W.obj X) (hc : IsCoalgebra w ⟨X, γ⟩) (f : X ⟶ Y) :
    fromCofree w X Y (toCofree w X Y γ hc f).arrow = f :=
  have law : eps w X ⊚ γ = 𝟙 X := hc.counit
  calc eps w Y ⊚ (W.map f ⊚ γ)
    _ = (eps w Y ⊚ W.map f) ⊚ γ := (Category.assoc _ _ _).symm
    _ = (f ⊚ eps w X) ⊚ γ       := by rw [eps_nat]
    _ = f ⊚ (eps w X ⊚ γ)       := Category.assoc _ _ _
    _ = f                       := by rw [law, Category.comp_id]

/-- Homomorphism, arrow, homomorphism. A counit law of the comonad is needed. -/
theorem to_from (w : ComonadOn W) (X Y : C) (γ : X ⟶ W.obj X) (hc : IsCoalgebra w ⟨X, γ⟩)
    (h : X ⟶ W.obj Y) (hom : del w Y ⊚ h = W.map h ⊚ γ) :
    (toCofree w X Y γ hc (fromCofree w X Y h)).arrow = h :=
  calc W.map (eps w Y ⊚ h) ⊚ γ
    _ = (W.map (eps w Y) ⊚ W.map h) ⊚ γ := by rw [W.map_comp]
    _ = W.map (eps w Y) ⊚ (W.map h ⊚ γ) := Category.assoc _ _ _
    _ = W.map (eps w Y) ⊚ (del w Y ⊚ h) := by rw [hom]
    _ = (W.map (eps w Y) ⊚ del w Y) ⊚ h := (Category.assoc _ _ _).symm
    _ = h                               := by rw [map_eps_del, Category.id_comp]
-- #endregion
end

/-! ### The way through Yoneda -/

-- #region two_questions
/-- `get` and `set` are two questions to the one store that `v` hides. -/
theorem get_from_back {S A : Type} (v : VL S A) (s : S) : v.toLens.get s = (back v s).2 :=
  (v.natural (position A) here s).symm

theorem set_from_back {S A : Type} (v : VL S A) (s : S) (b : A) : v.toLens.set s b = (back v s).1 b :=
  (v.natural (entry b) here s).symm
-- #endregion

-- #region vl_laws
/-- GetPut: with nothing around it, a handler that changes nothing changes nothing. -/
theorem vl_id {S A : Type} (l : Lens S A) : l.lift idF (fun a => a) = (fun s => s) ↔ l.GetPut :=
  ⟨fun h s => congrFun h s, fun h => funext h⟩

/-- PutGet and PutPut: two passes, one inside the other, are one pass. -/
theorem vl_twice {S A : Type} (l : Lens S A) (pg : l.PutGet) (pp : l.PutPut) (F G : Functor Type Type)
    (j : A → F.obj A) (k : A → G.obj A) :
    l.lift (G.comp F) (fun a => G.map (A := A) (B := F.obj A) j (k a))
      = fun s => G.map (A := S) (B := F.obj S) (l.lift F j) (l.lift G k s) := by
  funext s
  -- what happens to a single `a` inside `G`
  have inner : (fun a => F.map (A := A) (B := S) (l.set s) (j a)) = fun a => l.lift F j (l.set s a) := by
    funext a
    show F.map (l.set s) (j a) = F.map (l.set (l.set s a)) (j (l.get (l.set s a)))
    rw [pg s a, show l.set (l.set s a) = l.set s from funext (pp s a)]
  calc G.map (A := F.obj A) (B := F.obj S) (F.map (A := A) (B := S) (l.set s)) (G.map (A := A) (B := F.obj A) j (k (l.get s)))
    _ = G.map (A := A) (B := F.obj S) (fun a => F.map (A := A) (B := S) (l.set s) (j a)) (k (l.get s)) :=
        (congrFun (G.map_comp (A := A) (B := F.obj A) (X := F.obj S)
          (F.map (A := A) (B := S) (l.set s)) j) (k (l.get s))).symm
    _ = G.map (A := A) (B := F.obj S) (fun a => l.lift F j (l.set s a)) (k (l.get s)) := by rw [inner]
    _ = G.map (A := S) (B := F.obj S) (l.lift F j) (G.map (A := A) (B := S) (l.set s) (k (l.get s))) :=
        congrFun (G.map_comp (A := A) (B := S) (X := F.obj S) (l.lift F j) (l.set s)) (k (l.get s))
-- #endregion

-- #region four_types
def toPVL {S T A B : Type} (l : PLens S T A B) : PVL S T A B where
  run F k s := F.map (l.set s) (k (l.get s))
  natural α k s := congrFun (α.naturality (l.set s)) (k (l.get s)) |>.symm

/-- Ask with `F = IStore A B` and the store that hides nothing. -/
def ofPVL {S T A B : Type} (v : PVL S T A B) : PLens S T A B where
  get s := (v.run (istoreF A B) (fun a => (fun b => b, a)) s).2
  set s := (v.run (istoreF A B) (fun a => (fun b => b, a)) s).1

theorem ofPVL_toPVL {S T A B : Type} (l : PLens S T A B) : ofPVL (toPVL l) = l := rfl
-- #endregion

-- #region compose_stores
/-- The composite, computed from two transformations at the store `here s`. -/
theorem compose_stores {S A B : Type} (l : Lens S A) (m : Lens A B) (s : S) :
    (toNat m).app S ((toNat l).app S (here s))
      = (fun b => l.set s (m.set (l.get s) b), m.get (l.get s)) := rfl
-- #endregion

end Cats.II.L9_2.Solutions
