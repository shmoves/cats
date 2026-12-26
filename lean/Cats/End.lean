/-
Profunctors on one category, wedges and ends. Shared by III 6.1 to 7.2.
As in `Cats.Hom`, `C` has its arrows in `Type`.
-/
import Cats.Hom
namespace Cats

universe u w

variable {C : Type u} [Category.{u, 0} C]

-- #region prof
/-- A profunctor on `C`: turns arrows round in the first place, keeps them in the second. -/
abbrev Prof (C : Type u) [Category.{u, 0} C] := Functor (Op C × C) Type

variable (P : Prof C)

abbrev Prof.at (a b : C) : Type := P.obj (⟨a⟩, b)

/-- Lift a pair of arrows. -/
def Prof.dimap {a a' b b' : C} (f : a' ⟶ a) (g : b ⟶ b') : P.at a b → P.at a' b' :=
  P.map (A := (⟨a⟩, b)) (B := (⟨a'⟩, b')) (f, g)

def Prof.lmap {a a' b : C} (f : a' ⟶ a) : P.at a b → P.at a' b := P.dimap f (𝟙 b)
def Prof.rmap {a b b' : C} (g : b ⟶ b') : P.at a b → P.at a b' := P.dimap (𝟙 a) g
-- #endregion

-- #region hom-prof
/-- The hom-functor in both places. -/
def homProf (C : Type u) [Category.{u, 0} C] : Prof C where
  obj x := x.1.unop ⟶ x.2
  map {x y} p := fun h : x.1.unop ⟶ x.2 => p.2 ⊚ (Category.comp (Obj := C) h p.1)
  map_id x := by
    funext h
    show 𝟙 x.2 ⊚ (Category.comp (Obj := C) h (𝟙 x.1.unop)) = h
    rw [Category.id_comp, Category.comp_id]
  map_comp {x y z} q p := by
    funext h
    show Category.comp (Obj := C) (Category.comp q.2 p.2) (Category.comp h (Category.comp (Obj := C) p.1 q.1))
       = Category.comp (Obj := C) q.2 (Category.comp (Category.comp p.2 (Category.comp h p.1)) q.1)
    simp only [Category.assoc]
-- #endregion

-- #region wedge
/-- A wedge over `P`: one function to every diagonal entry.
For `f : a ⟶ b`, both ways from the apex to `P a b` agree. -/
structure Wedge (S : Type w) where
  leg   : (a : C) → S → P.at a a
  wedge : ∀ {a b : C} (f : a ⟶ b) (s : S), P.rmap f (leg a s) = P.lmap f (leg b s)
-- #endregion

-- #region end
/-- The end of `P`: all families of diagonal elements that satisfy the wedge condition. -/
def End : Type u :=
  { x : (a : C) → P.at a a // ∀ {a b : C} (f : a ⟶ b), P.rmap f (x a) = P.lmap f (x b) }

def End.wedge : Wedge P (End P) := ⟨fun a x => x.1 a, fun f x => x.2 f⟩
-- #endregion

-- #region end-universal
/-- Every wedge factors through the end, in exactly one way. -/
theorem End.universal {P : Prof C} {S : Type w} (W : Wedge P S) :
    ∃ h : S → End P, (∀ a s, (End.wedge P).leg a (h s) = W.leg a s) ∧
      ∀ k : S → End P, (∀ a s, (End.wedge P).leg a (k s) = W.leg a s) → k = h :=
  ⟨fun s => ⟨fun a => W.leg a s, fun f => W.wedge f s⟩, fun _ _ => rfl,
   fun _ hk => funext fun s => Subtype.ext (funext fun a => hk a s)⟩
-- #endregion

end Cats
