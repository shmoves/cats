/-
Lecture 7.2: EXERCISES. Replace each `sorry` with a proof or a definition.

Open the `lean/` folder in VS Code (with the Lean 4 extension), or run `lake build` in it.
A finished exercise makes the "declaration uses `sorry`" warning disappear.

The laws of a category are `Category.id_comp`, `Category.comp_id`, `Category.assoc`.
The laws of a functor `F` are `F.map_id` and `F.map_comp`.

Tactics that are enough for this file:
  `rfl`                        both sides compute to the same thing
  `rw [h]`, `rw [← h]`         rewrite the goal with an equation
  `show …`                     state the goal in another form that means the same
  `funext x`                   to show that two functions are equal, show it at an arbitrary x
  `cases s with`               one goal per constructor
  `induction r with`           the same, plus a hypothesis for each smaller part
  `congrArg F h`               from `h : x = y` get `F x = F y`
  `congrFun h x`               from `h : p = q` get `p x = q x`
-/
import Cats.I.L7_2.Defs
namespace Cats.I.L7_2.Exercises
open Cats Cats.I.L7_2

universe u v u₁ v₁ u₂ v₂ u₃ v₃

/-! ### Monoidal categories -/

-- #region plus_initial
/-- `A`, with the injections `𝟙 A` and `i`, has the universal property of `A + I`. -/
theorem plus_initial {C : Type u} [Category.{u, v} C] {A I : C} (i : I ⟶ A)
    (unique : ∀ {X : C} (h k : I ⟶ X), h = k)      -- at most one arrow out of `I`
    {X : C} (p : A ⟶ X) (q : I ⟶ X) :              -- a rival
    ∃ m : A ⟶ X, (m ⊚ 𝟙 A = p ∧ m ⊚ i = q) ∧
      ∀ n : A ⟶ X, (n ⊚ 𝟙 A = p ∧ n ⊚ i = q) → n = m := by
  sorry
-- #endregion

-- #region tensor_iso
/-- Isomorphic parts give isomorphic tensors. -/
def tensorIso {C : Type u} [Category.{u, v} C] (T : Tensor C) {X X' Y Y' : C}
    (e : Iso X X') (d : Iso Y Y') : Iso (T.ob X Y) (T.ob X' Y') where
  to   := sorry
  back := sorry
  back_to := sorry
  to_back := sorry
-- #endregion

-- #region these
def theseF : Bifunctor Type Type Type where
  obj X := These X.1 X.2
  map h := sorry
  map_id _ := sorry
  map_comp _ _ := sorry

/-- `Empty` is a unit. -/
def theseEmpty (A : Type) : Iso (C := Type) (These Empty A) A where
  to   := sorry
  back := sorry
  back_to := sorry
  to_back := sorry
-- #endregion

/-! ### Functors from building blocks -/

-- #region maybe_option
def toOption {A : Type} : Unit ⊕ A → Option A := sorry
def ofOption {A : Type} : Option A → Unit ⊕ A := sorry

theorem ofOption_toOption {A : Type} (s : Unit ⊕ A) : ofOption (toOption s) = s := by
  sorry

theorem toOption_ofOption {A : Type} (m : Option A) : toOption (ofOption m) = m := by
  sorry

/-- The assembled map and the hand-written one do the same. -/
theorem toOption_map {A B : Type} (f : A → B) (s : Unit ⊕ A) :
    toOption (maybeF.map f s) = Option.map f (toOption s) := by
  sorry
-- #endregion

-- #region constB
/-- `Const` with both arguments free. -/
def constB {C : Type u₁} [Category.{u₁, v₁} C] {D : Type u₂} [Category.{u₂, v₂} D] :
    Bifunctor C D C where
  obj X := X.1
  map h := sorry
  map_id _ := sorry
  map_comp _ _ := sorry
-- #endregion

-- #region recipe_laws
theorem recipe_map_id {A : Type} (r : Recipe) : ∀ x : r.type A, r.map id x = x := by
  sorry

theorem recipe_map_comp {A B C : Type} (g : B → C) (f : A → B) (r : Recipe) :
    ∀ x : r.type A, r.map (g ∘ f) x = r.map g (r.map f x) := by
  sorry
-- #endregion

/-! ### Contravariant functors -/

-- #region by_key
/-- Compare two `B`s by comparing their keys. -/
def byKey {A B : Type} (key : B → A) (c : Compare A) : Compare B := sorry

theorem byKey_id {A : Type} (c : Compare A) : byKey id c = c := sorry

theorem byKey_comp {A B C : Type} (f : B → A) (g : C → B) (c : Compare A) :
    byKey (f ∘ g) c = byKey g (byKey f c) := sorry

/-- If any two `A`s can be compared, so can any two `B`s. -/
theorem byKey_total {A B : Type} (key : B → A) (c : Compare A)
    (total : ∀ a a', c a a' = true ∨ c a' a = true) (x y : B) :
    byKey key c x y = true ∨ byKey key c y x = true :=
  sorry
-- #endregion

-- #region contra_twice
/-- Contravariant after contravariant is covariant. -/
def contraTwice {C : Type u₁} [Category.{u₁, v₁} C] {D : Type u₂} [Category.{u₂, v₂} D]
    {E : Type u₃} [Category.{u₃, v₃} E]
    (G : Functor (Op D) E) (F : Functor (Op C) D) : Functor C E where
  obj A := G.obj ⟨F.obj ⟨A⟩⟩
  map {A B} f :=
    let Ff : F.obj ⟨B⟩ ⟶ F.obj ⟨A⟩ := F.map (A := ⟨B⟩) (B := ⟨A⟩) f    -- turned once
    sorry
  map_id A := sorry
  map_comp g f := sorry
-- #endregion

-- #region codec
/-- What do you need in order to turn a `Codec A` into a `Codec B`? Here you get both. -/
def Codec.adapt {A B : Type} (there : A → B) (back : B → A) (c : Codec A) : Codec B where
  encode b := sorry
  decode s := sorry
-- #endregion

/-! ### Profunctors -/

-- #region no_bimap
/-- The function type cannot be a bifunctor: already the types are impossible. -/
theorem no_bimap
    (bimap : {A A' B B' : Type} → (A → A') → (B → B') → (A → B) → (A' → B')) : False :=
  sorry
-- #endregion

-- #region homP
/-- Arrows from `A` to `B`, in any category whose hom-sets are small enough to be a `Type`. -/
def homP {C : Type u} [Category.{u, 0} C] : Functor (Op C × C) Type where
  obj X := X.1.unop ⟶ X.2
  map φ := fun h => sorry
  map_id X := sorry
  map_comp ψ φ := sorry
-- #endregion

-- #region two_halves
/-- First change the argument, then the result. -/
theorem dimap_split (P : Profunctor) {A A' B B' : Type} (f : A' → A) (g : B → B')
    (x : P.obj (⟨A⟩, B)) :
    P.map (A := (⟨A⟩, B)) (B := (⟨A'⟩, B')) (f, g) x = rmap P g (lmap P f x) := by
  sorry

/-- First change the result, then the argument. -/
theorem dimap_split' (P : Profunctor) {A A' B B' : Type} (f : A' → A) (g : B → B')
    (x : P.obj (⟨A⟩, B)) :
    P.map (A := (⟨A⟩, B)) (B := (⟨A'⟩, B')) (f, g) x = lmap P f (rmap P g x) := by
  sorry
-- #endregion

-- #region star
/-- Functions with a decorated result, `A → M B`, for a functor `M`. -/
def star (M : Functor Type Type) : Profunctor where
  obj X := X.1.unop → M.obj X.2
  map φ := fun h a' => sorry
  map_id X := sorry
  map_comp ψ φ := sorry
-- #endregion

end Cats.I.L7_2.Exercises
