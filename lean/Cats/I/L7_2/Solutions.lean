/-
Lecture 7.2: SOLUTIONS. Try `Exercises.lean` first.
-/
import Cats.I.L7_2.Defs
namespace Cats.I.L7_2.Solutions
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
  refine ⟨p, ⟨Category.comp_id p, unique _ _⟩, ?_⟩
  intro n hn
  exact (Category.comp_id n).symm.trans hn.1       -- n = n ⊚ 𝟙 A = p
-- #endregion

-- #region tensor_iso
/-- Isomorphic parts give isomorphic tensors. -/
def tensorIso {C : Type u} [Category.{u, v} C] (T : Tensor C) {X X' Y Y' : C}
    (e : Iso X X') (d : Iso Y Y') : Iso (T.ob X Y) (T.ob X' Y') where
  to   := T.ar e.to d.to
  back := T.ar e.back d.back
  back_to := by
    show T.bi.map _ ⊚ T.bi.map _ = _
    rw [← T.bi.map_comp, ← T.bi.map_id]
    exact congrArg T.bi.map (Prod.ext e.back_to d.back_to)
  to_back := by
    show T.bi.map _ ⊚ T.bi.map _ = _
    rw [← T.bi.map_comp, ← T.bi.map_id]
    exact congrArg T.bi.map (Prod.ext e.to_back d.to_back)
-- #endregion

-- #region these
def theseF : Bifunctor Type Type Type where
  obj X := These X.1 X.2
  map h := fun
    | .this a   => .this (h.1 a)
    | .that b   => .that (h.2 b)
    | .both a b => .both (h.1 a) (h.2 b)
  map_id _ := by funext t; cases t <;> rfl
  map_comp _ _ := by funext t; cases t <;> rfl

/-- `Empty` is a unit. Only `that` can be built. -/
def theseEmpty (A : Type) : Iso (C := Type) (These Empty A) A where
  to
    | .this e   => e.elim
    | .that a   => a
    | .both e _ => e.elim
  back a  := .that a
  back_to := by
    funext t
    cases t with
    | this e   => exact e.elim
    | that a   => rfl
    | both e _ => exact e.elim
  to_back := rfl
-- #endregion

/-! ### Functors from building blocks -/

-- #region maybe_option
def toOption {A : Type} : Unit ⊕ A → Option A
  | .inl () => none
  | .inr a  => some a

def ofOption {A : Type} : Option A → Unit ⊕ A
  | none   => .inl ()
  | some a => .inr a

theorem ofOption_toOption {A : Type} (s : Unit ⊕ A) : ofOption (toOption s) = s := by
  cases s <;> rfl

theorem toOption_ofOption {A : Type} (m : Option A) : toOption (ofOption m) = m := by
  cases m <;> rfl

/-- The assembled map and the hand-written one do the same. -/
theorem toOption_map {A B : Type} (f : A → B) (s : Unit ⊕ A) :
    toOption (maybeF.map f s) = Option.map f (toOption s) := by
  cases s <;> rfl
-- #endregion

-- #region constB
/-- `Const` with both arguments free: keep the first object, forget the second. -/
def constB {C : Type u₁} [Category.{u₁, v₁} C] {D : Type u₂} [Category.{u₂, v₂} D] :
    Bifunctor C D C where
  obj X := X.1
  map h := h.1
  map_id _ := rfl
  map_comp _ _ := rfl
-- #endregion

-- #region recipe_laws
theorem recipe_map_id {A : Type} (r : Recipe) : ∀ x : r.type A, r.map id x = x := by
  induction r with
  | const K => intro k; rfl
  | hole    => intro a; rfl
  | times p q hp hq =>
    intro (x, y)
    show (p.map id x, q.map id y) = (x, y)
    rw [hp, hq]
  | plus p q hp hq =>
    intro s
    cases s with
    | inl x => exact congrArg Sum.inl (hp x)
    | inr y => exact congrArg Sum.inr (hq y)

theorem recipe_map_comp {A B C : Type} (g : B → C) (f : A → B) (r : Recipe) :
    ∀ x : r.type A, r.map (g ∘ f) x = r.map g (r.map f x) := by
  induction r with
  | const K => intro k; rfl
  | hole    => intro a; rfl
  | times p q hp hq =>
    intro (x, y)
    show (p.map (g ∘ f) x, q.map (g ∘ f) y) = (p.map g (p.map f x), q.map g (q.map f y))
    rw [hp, hq]
  | plus p q hp hq =>
    intro s
    cases s with
    | inl x => exact congrArg Sum.inl (hp x)
    | inr y => exact congrArg Sum.inr (hq y)

/-- Every recipe is a functor. Nobody ever has to prove this again. -/
def Recipe.functor (r : Recipe) : Functor Type Type where
  obj := r.type
  map f := r.map f
  map_id _ := funext (recipe_map_id r)
  map_comp g f := funext (recipe_map_comp g f r)
-- #endregion

/-! ### Contravariant functors -/

-- #region by_key
def byKey {A B : Type} (key : B → A) (c : Compare A) : Compare B :=
  fun x y => c (key x) (key y)

theorem byKey_id {A : Type} (c : Compare A) : byKey id c = c := rfl

theorem byKey_comp {A B C : Type} (f : B → A) (g : C → B) (c : Compare A) :
    byKey (f ∘ g) c = byKey g (byKey f c) := rfl

/-- If any two `A`s can be compared, so can any two `B`s. -/
theorem byKey_total {A B : Type} (key : B → A) (c : Compare A)
    (total : ∀ a a', c a a' = true ∨ c a' a = true) (x y : B) :
    byKey key c x y = true ∨ byKey key c y x = true :=
  total (key x) (key y)
-- #endregion

-- #region contra_twice
/-- Contravariant after contravariant is covariant. -/
def contraTwice {C : Type u₁} [Category.{u₁, v₁} C] {D : Type u₂} [Category.{u₂, v₂} D]
    {E : Type u₃} [Category.{u₃, v₃} E]
    (G : Functor (Op D) E) (F : Functor (Op C) D) : Functor C E where
  obj A := G.obj ⟨F.obj ⟨A⟩⟩
  map {A B} f :=
    let Ff : F.obj ⟨B⟩ ⟶ F.obj ⟨A⟩ := F.map (A := ⟨B⟩) (B := ⟨A⟩) f    -- turned once
    G.map (A := ⟨F.obj ⟨A⟩⟩) (B := ⟨F.obj ⟨B⟩⟩) Ff                     -- turned back
  map_id A := by
    show G.map (F.map (𝟙 (⟨A⟩ : Op C))) = _
    rw [F.map_id]
    exact G.map_id ⟨F.obj ⟨A⟩⟩
  map_comp {A B X} g f := by
    show G.map (F.map (A := ⟨X⟩) (B := ⟨A⟩) (Category.comp (Obj := Op C) (B := ⟨B⟩) f g)) = _
    rw [F.map_comp]
    exact G.map_comp (A := ⟨F.obj ⟨A⟩⟩) (B := ⟨F.obj ⟨B⟩⟩) (X := ⟨F.obj ⟨X⟩⟩) _ _
-- #endregion

-- #region codec
def Codec.adapt {A B : Type} (there : A → B) (back : B → A) (c : Codec A) : Codec B where
  encode b := c.encode (back b)
  decode s := (c.decode s).map there
-- #endregion

/-! ### Profunctors -/

-- #region no_bimap
/-- The function type cannot be a bifunctor: already the types are impossible. -/
theorem no_bimap
    (bimap : {A A' B B' : Type} → (A → A') → (B → B') → (A → B) → (A' → B')) : False :=
  (bimap (fun _ : Empty => ()) (id : Empty → Empty) id ()).elim
-- #endregion

-- #region homP
/-- Arrows from `A` to `B`, in any category whose hom-sets are small enough to be a `Type`. -/
def homP {C : Type u} [Category.{u, 0} C] : Functor (Op C × C) Type where
  obj X := X.1.unop ⟶ X.2
  map φ := fun h => φ.2 ⊚ (h ⊚ φ.1)
  map_id X := by
    funext h
    show 𝟙 X.2 ⊚ (h ⊚ 𝟙 X.1.unop) = h
    rw [Category.comp_id, Category.id_comp]
  map_comp {X Y Z} ψ φ := by
    funext h
    show Category.comp (Obj := C) (ψ.2 ⊚ φ.2) (h ⊚ Category.comp (Obj := C) φ.1 ψ.1) =
      Category.comp (Obj := C) ψ.2 ((φ.2 ⊚ (h ⊚ φ.1)) ⊚ ψ.1)
    rw [Category.assoc, Category.assoc, Category.assoc]
-- #endregion

-- #region two_halves
/-- From `dimap` to the two halves, and back. The order of the halves does not matter. -/
theorem dimap_split (P : Profunctor) {A A' B B' : Type} (f : A' → A) (g : B → B')
    (x : P.obj (⟨A⟩, B)) :
    P.map (A := (⟨A⟩, B)) (B := (⟨A'⟩, B')) (f, g) x = rmap P g (lmap P f x) := by
  have h := P.map_comp (A := (⟨A⟩, B)) (B := (⟨A'⟩, B)) (X := (⟨A'⟩, B'))
    (𝟙 (⟨A'⟩ : Op Type), g) (f, 𝟙 B)
  exact congrFun h x

theorem dimap_split' (P : Profunctor) {A A' B B' : Type} (f : A' → A) (g : B → B')
    (x : P.obj (⟨A⟩, B)) :
    P.map (A := (⟨A⟩, B)) (B := (⟨A'⟩, B')) (f, g) x = lmap P f (rmap P g x) := by
  have h := P.map_comp (A := (⟨A⟩, B)) (B := (⟨A⟩, B')) (X := (⟨A'⟩, B'))
    (f, 𝟙 B') (𝟙 (⟨A⟩ : Op Type), g)
  exact congrFun h x
-- #endregion

-- #region star
/-- Functions with a decorated result, `A → M B`, for a functor `M`. -/
def star (M : Functor Type Type) : Profunctor where
  obj X := X.1.unop → M.obj X.2
  map φ := fun h a' => M.map φ.2 (h (φ.1 a'))
  map_id X := by
    funext h a
    show M.map (𝟙 X.2) (h a) = h a
    rw [M.map_id]; rfl
  map_comp ψ φ := by
    funext h a
    show M.map (ψ.2 ⊚ φ.2) (h (φ.1 (ψ.1 a))) = M.map ψ.2 (M.map φ.2 (h (φ.1 (ψ.1 a))))
    rw [M.map_comp]; rfl
-- #endregion

end Cats.I.L7_2.Solutions
