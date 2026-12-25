/-
Lecture 7.1: SOLUTIONS. Spoilers! Work in `Exercises.lean` first.
-/
import Cats.I.L7_1.Defs
namespace Cats.I.L7_1.Solutions
open Cats Cats.I.L2_1 Cats.I.L7_1

universe u₁ v₁ u₂ v₂ u₃ v₃

variable {C : Type u₁} [Category.{u₁, v₁} C] {D : Type u₂} [Category.{u₂, v₂} D]
  {E : Type u₃} [Category.{u₃, v₃} E]

-- #region safe_tail_map
theorem safe_tail_map {A B : Type} (f : A → B) (xs : List A) :
    safeTail (List.map f xs) = Option.map (List.map f) (safeTail xs) := by
  cases xs with
  | nil => rfl          -- both sides are `none`
  | cons x xs => rfl    -- both sides are `some (List.map f xs)`
-- #endregion

-- #region faithful_comp
theorem faithful_comp (G : Functor D E) (F : Functor C D)
    (hG : Faithful G) (hF : Faithful F) : Faithful (G.comp F) := by
  intro A B f g h
  apply hF              -- it is enough that F.map f = F.map g
  apply hG              -- it is enough that G.map (F.map f) = G.map (F.map g)
  exact h

theorem faithful_of_comp (G : Functor D E) (F : Functor C D)
    (h : Faithful (G.comp F)) : Faithful F := by
  intro A B f g e
  apply h
  show G.map (F.map f) = G.map (F.map g)
  rw [e]
-- #endregion

-- #region iso_pair
theorem iso_pair {A A' : C} {B B' : D} (f : A ⟶ A') (g : B ⟶ B') :
    IsIso (Obj := C × D) (A := (A, B)) (B := (A', B')) (f, g) ↔ IsIso f ∧ IsIso g := by
  constructor
  · intro ⟨k, h₁, h₂⟩       -- k is a pair (k.1, k.2)
    exact ⟨⟨k.1, congrArg Prod.fst h₁, congrArg Prod.fst h₂⟩,
           ⟨k.2, congrArg Prod.snd h₁, congrArg Prod.snd h₂⟩⟩
  · intro ⟨⟨f', f₁, f₂⟩, ⟨g', g₁, g₂⟩⟩
    exact ⟨(f', g'), Prod.ext f₁ g₁, Prod.ext f₂ g₂⟩
-- #endregion

-- #region cat_product
/-- Two functors out of `E` give one functor into the product category. -/
def both (F : Functor E C) (G : Functor E D) : Functor E (C × D) where
  obj X := (F.obj X, G.obj X)
  map h := (F.map h, G.map h)
  map_id X     := Prod.ext (F.map_id X) (G.map_id X)
  map_comp k h := Prod.ext (F.map_comp k h) (G.map_comp k h)

theorem fst_both (F : Functor E C) (G : Functor E D) : fstF.comp (both F G) = F := rfl
theorem snd_both (F : Functor E C) (G : Functor E D) : sndF.comp (both F G) = G := rfl

theorem both_unique (F : Functor E C) (G : Functor E D) (M : Functor E (C × D))
    (h₁ : fstF.comp M = F) (h₂ : sndF.comp M = G) : M = both F G := by
  subst h₁              -- replace F by fstF.comp M everywhere
  subst h₂
  rfl
-- #endregion

-- #region sum_bifunctor
def sumBi : Bifunctor Type Type Type where
  obj P := P.1 ⊕ P.2
  map h
    | .inl a => .inl (h.1 a)
    | .inr b => .inr (h.2 b)
  map_id _     := by funext s; cases s <;> rfl
  map_comp _ _ := by funext s; cases s <;> rfl
-- #endregion

-- #region fix_second
/-- Hold the second argument at `B`. -/
def fixSecond (F : Bifunctor C D E) (B : D) : Functor C E where
  obj A := F.obj (A, B)
  map {A A'} f := F.map (A := (A, B)) (B := (A', B)) (f, 𝟙 B)
  map_id A := F.map_id (A, B)
  map_comp {A₁ A₂ A₃} f' f := by
    have h := F.map_comp (A := (A₁, B)) (B := (A₂, B)) (X := (A₃, B)) (f', 𝟙 B) (f, 𝟙 B)
    rw [← h]
    show F.map (A := (A₁, B)) (B := (A₃, B)) (f' ⊚ f, 𝟙 B)
       = F.map (A := (A₁, B)) (B := (A₃, B)) (f' ⊚ f, 𝟙 B ⊚ 𝟙 B)
    rw [Category.id_comp]
-- #endregion

-- #region to_bifunctor
/-- Separately functorial, plus interchange: that is a bifunctor. -/
def toBifunctor (S : Separate C D E) (swap : S.Interchange) : Bifunctor C D E where
  obj P := S.obj P.1 P.2
  map {P Q} h := S.right Q.1 h.2 ⊚ S.left h.1 P.2
  map_id P := by
    show S.right P.1 (𝟙 P.2) ⊚ S.left (𝟙 P.1) P.2 = _
    rw [S.right_id, S.left_id, Category.id_comp]
  map_comp {P Q R} k h := by
    show S.right R.1 (k.2 ⊚ h.2) ⊚ S.left (k.1 ⊚ h.1) P.2
       = (S.right R.1 k.2 ⊚ S.left k.1 Q.2) ⊚ (S.right Q.1 h.2 ⊚ S.left h.1 P.2)
    calc S.right R.1 (k.2 ⊚ h.2) ⊚ S.left (k.1 ⊚ h.1) P.2
      _ = (S.right R.1 k.2 ⊚ S.right R.1 h.2) ⊚ (S.left k.1 P.2 ⊚ S.left h.1 P.2) := by
            rw [S.right_comp, S.left_comp]
      _ = S.right R.1 k.2 ⊚ ((S.right R.1 h.2 ⊚ S.left k.1 P.2) ⊚ S.left h.1 P.2) := by
            simp only [Category.assoc]
      _ = S.right R.1 k.2 ⊚ ((S.left k.1 Q.2 ⊚ S.right Q.1 h.2) ⊚ S.left h.1 P.2) := by
            rw [swap]                 -- the only place where it is used
      _ = (S.right R.1 k.2 ⊚ S.left k.1 Q.2) ⊚ (S.right Q.1 h.2 ⊚ S.left h.1 P.2) := by
            simp only [Category.assoc]
-- #endregion

-- #region logs
theorem logs_interchange (M : Type) [Log M] :
    (loggedPair M).Interchange ↔ ∀ x y : M, Log.op x y = Log.op y x := by
  constructor
  · intro h x y
    -- two functions from `Unit` that do nothing except log `x` and `y`
    let f : Unit → Unit × M := fun _ => ((), x)
    let g : Unit → Unit × M := fun _ => ((), y)
    have e := h (A := Unit) (A' := Unit) (B := Unit) (B' := Unit) f g
    exact congrArg Prod.snd (congrFun e ((), ()))
  · intro comm A A' B B' f g
    funext (a, b)
    exact Prod.ext rfl (comm (f a).2 (g b).2)
-- #endregion

-- #region times_pair
theorem times_pair {X A A' B B' : C} (P : ProductOf A B) (P' : ProductOf A' B')
    (f : A ⟶ A') (g : B ⟶ B') (h : X ⟶ A) (k : X ⟶ B) :
    times P P' f g ⊚ P.pair h k = P'.pair (f ⊚ h) (g ⊚ k) := by
  apply P'.unique
  · rw [← Category.assoc, p_times, Category.assoc, P.p_pair, P'.p_pair]
  · rw [← Category.assoc, q_times, Category.assoc, P.q_pair, P'.q_pair]
-- #endregion

-- #region plus_laws
theorem plus_id {A B : C} (S : CoproductOf A B) : plus S S (𝟙 A) (𝟙 B) = 𝟙 S.obj := by
  apply S.unique                      -- both sides are arrows out of a coproduct
  · rw [plus_i, Category.comp_id, Category.id_comp]
  · rw [plus_j, Category.comp_id, Category.id_comp]

theorem plus_comp {A A' A'' B B' B'' : C}
    (S : CoproductOf A B) (S' : CoproductOf A' B') (S'' : CoproductOf A'' B'')
    (f' : A' ⟶ A'') (f : A ⟶ A') (g' : B' ⟶ B'') (g : B ⟶ B') :
    plus S S'' (f' ⊚ f) (g' ⊚ g) = plus S' S'' f' g' ⊚ plus S S' f g := by
  apply S.unique
  · rw [plus_i, Category.assoc, plus_i, ← Category.assoc, ← Category.assoc, plus_i]
  · rw [plus_j, Category.assoc, plus_j, ← Category.assoc, ← Category.assoc, plus_j]
-- #endregion

end Cats.I.L7_1.Solutions
