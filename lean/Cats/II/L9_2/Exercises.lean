/-
Lecture II 9.2: exercises. Replace every `sorry`. The solutions are in `Solutions.lean`.
-/
import Cats.II.L9_2.Defs
namespace Cats.II.L9_2.Exercises
open Cats Cats.II.L9_2
open Cats.I.L10_1 (listMonad listJoin)
open Cats.II.L7_2 (eps del eps_nat del_nat map_eps_del)
open Cats.II.L9_1 (Lens Store storeF here VL PLens constF idF)

universe u v

/-! ### Structures that fit -/

-- #region monoid_of_algebra
/-- `α []` is a unit … (on the right it works in the same way) -/
theorem unit_mul {M : Type} (α : List M → M) (h : IsAlgebra listM ⟨M, α⟩) (x : M) :
    α [α [], x] = x :=
  have one (y : M) : α [y] = y := congrFun h.unit y
  have flat (xss : List (List M)) : α (listJoin xss) = α (xss.map α) := congrFun h.mult xss
  sorry

/-- … and `α [x, y]` is an associative multiplication. -/
theorem mul_assoc {M : Type} (α : List M → M) (h : IsAlgebra listM ⟨M, α⟩) (x y z : M) :
    α [α [x, y], z] = α [x, α [y, z]] :=
  have one (y : M) : α [y] = y := congrFun h.unit y
  have flat (xss : List (List M)) : α (listJoin xss) = α (xss.map α) := congrFun h.mult xss
  sorry
-- #endregion

-- #region labels
theorem labels {X E : Type} (γ : X → X × E) :
    IsCoalgebra (envW E) ⟨X, γ⟩ ↔ ∀ x, (γ x).1 = x := by
  sorry
-- #endregion

-- #region streams
theorem streams {X : Type} (γ : X → (Nat → X)) (h : IsCoalgebra streamW ⟨X, γ⟩) (x : X) (n : Nat) :
    γ x (n + 1) = γ (γ x n) 1 := by
  sorry
-- #endregion

/-! ### Lenses as coalgebras -/

-- #region homs
theorem homs {S T A : Type} (l : Lens S A) (m : Lens T A) (h : S → T) :
    (m.toStore ∘ h = (storeF A).map (A := S) (B := T) h ∘ l.toStore)
      ↔ (∀ s, m.get (h s) = l.get s) ∧ (∀ s a, m.set (h s) a = h (l.set s a)) := by
  sorry
-- #endregion

section
variable {C : Type u} [Category.{u, v} C] {W : Functor C C}

-- #region cofree_adjunction
def toCofree (w : ComonadOn W) (X Y : C) (γ : X ⟶ W.obj X) (hc : IsCoalgebra w ⟨X, γ⟩) (f : X ⟶ Y) :
    Coalgebra.Hom ⟨X, γ⟩ (cofree w Y) where
  arrow := W.map f ⊚ γ
  comm := sorry

def fromCofree (w : ComonadOn W) (X Y : C) (h : X ⟶ W.obj Y) : X ⟶ Y := eps w Y ⊚ h

theorem from_to (w : ComonadOn W) (X Y : C) (γ : X ⟶ W.obj X) (hc : IsCoalgebra w ⟨X, γ⟩) (f : X ⟶ Y) :
    fromCofree w X Y (toCofree w X Y γ hc f).arrow = f :=
  sorry

theorem to_from (w : ComonadOn W) (X Y : C) (γ : X ⟶ W.obj X) (hc : IsCoalgebra w ⟨X, γ⟩)
    (h : X ⟶ W.obj Y) (hom : del w Y ⊚ h = W.map h ⊚ γ) :
    (toCofree w X Y γ hc (fromCofree w X Y h)).arrow = h :=
  sorry
-- #endregion
end

/-! ### The way through Yoneda -/

-- #region two_questions
theorem get_from_back {S A : Type} (v : VL S A) (s : S) : v.toLens.get s = (back v s).2 :=
  sorry

theorem set_from_back {S A : Type} (v : VL S A) (s : S) (b : A) : v.toLens.set s b = (back v s).1 b :=
  sorry
-- #endregion

-- #region vl_laws
theorem vl_id {S A : Type} (l : Lens S A) : l.lift idF (fun a => a) = (fun s => s) ↔ l.GetPut :=
  sorry

theorem vl_twice {S A : Type} (l : Lens S A) (pg : l.PutGet) (pp : l.PutPut) (F G : Functor Type Type)
    (j : A → F.obj A) (k : A → G.obj A) :
    l.lift (G.comp F) (fun a => G.map (A := A) (B := F.obj A) j (k a))
      = fun s => G.map (A := S) (B := F.obj S) (l.lift F j) (l.lift G k s) := by
  sorry
-- #endregion

-- #region four_types
def toPVL {S T A B : Type} (l : PLens S T A B) : PVL S T A B where
  run F k s := sorry
  natural α k s := sorry

/-- Ask with `F = IStore A B` and the store that hides nothing. -/
def ofPVL {S T A B : Type} (v : PVL S T A B) : PLens S T A B where
  get s := sorry
  set s := sorry

theorem ofPVL_toPVL {S T A B : Type} (l : PLens S T A B) : ofPVL (toPVL l) = l := sorry
-- #endregion

-- #region compose_stores
theorem compose_stores {S A B : Type} (l : Lens S A) (m : Lens A B) (s : S) :
    (toNat m).app S ((toNat l).app S (here s)) = sorry := sorry
-- #endregion

end Cats.II.L9_2.Exercises
