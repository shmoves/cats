/-
Lecture 9.2: SOLUTIONS. Spoilers! Work in `Exercises.lean` first.
-/
import Cats.L9_2.Defs
namespace Cats.L9_2.Solutions
open Cats Cats.L2_1 Cats.L9_2

universe u v u₁ v₁ u₂ v₂ u₃ v₃

variable {C : Type u₁} [Category.{u₁, v₁} C] {D : Type u₂} [Category.{u₂, v₂} D]
  {E : Type u₃} [Category.{u₃, v₃} E]

-- #region vertical_cut
theorem first_toList (A : Type) : (first.vcomp toList).app A = id := by
  funext m; cases m <;> rfl

theorem toList_first (A : Type) (x : A) (xs : List A) :
    (toList.vcomp first).app A (x :: xs) = [x] := rfl
-- #endregion

-- #region nat_iso
/-- `IsIso (Obj := …) α` is the definition of Lecture 2.1, used in the functor category. -/
theorem isIso_iff_components {F G : Functor C D} (α : NatTrans F G) :
    IsIso (Obj := Functor C D) α ↔ ∀ A, IsIso (α.app A) := by
  constructor
  · intro ⟨β, ba, ab⟩ A
    -- two equal transformations have equal components
    exact ⟨β.app A, congrFun (congrArg NatTrans.app ba) A, congrFun (congrArg NatTrans.app ab) A⟩
  · intro h
    -- `choose` one inverse for each object
    let inv := fun A => (h A).choose
    have left  : ∀ A, inv A ⊚ α.app A = 𝟙 (F.obj A) := fun A => (h A).choose_spec.1
    have right : ∀ A, α.app A ⊚ inv A = 𝟙 (G.obj A) := fun A => (h A).choose_spec.2
    let β : NatTrans G F := {
      app := inv
      naturality := fun {A B} f =>
        calc F.map f ⊚ inv A
            = (inv B ⊚ α.app B) ⊚ (F.map f ⊚ inv A) := by rw [left, Category.id_comp]
          _ = inv B ⊚ ((α.app B ⊚ F.map f) ⊚ inv A) := by simp only [Category.assoc]
          _ = inv B ⊚ ((G.map f ⊚ α.app A) ⊚ inv A) := by rw [α.naturality]
          _ = inv B ⊚ G.map f := by rw [Category.assoc, right, Category.comp_id] }
    exact ⟨β, NatTrans.ext left, NatTrans.ext right⟩
-- #endregion

-- #region hcomp_natural
theorem hcomp_natural {G G' : Functor D E} {F F' : Functor C D} (β : NatTrans G G')
    (α : NatTrans F F') {A B : C} (f : A ⟶ B) :
    G'.map (F'.map f) ⊚ (β.app (F'.obj A) ⊚ G.map (α.app A))
      = (β.app (F'.obj B) ⊚ G.map (α.app B)) ⊚ G.map (F.map f) :=
  calc G'.map (F'.map f) ⊚ (β.app (F'.obj A) ⊚ G.map (α.app A))
      = (G'.map (F'.map f) ⊚ β.app (F'.obj A)) ⊚ G.map (α.app A) := (Category.assoc _ _ _).symm
    _ = (β.app (F'.obj B) ⊚ G.map (F'.map f)) ⊚ G.map (α.app A) := by rw [β.naturality]
    _ = β.app (F'.obj B) ⊚ (G.map (F'.map f) ⊚ G.map (α.app A)) := Category.assoc _ _ _
    _ = β.app (F'.obj B) ⊚ G.map (F'.map f ⊚ α.app A) := by rw [G.map_comp]
    _ = β.app (F'.obj B) ⊚ G.map (α.app B ⊚ F.map f) := by rw [α.naturality]
    _ = β.app (F'.obj B) ⊚ (G.map (α.app B) ⊚ G.map (F.map f)) := by rw [G.map_comp]
    _ = (β.app (F'.obj B) ⊚ G.map (α.app B)) ⊚ G.map (F.map f) := (Category.assoc _ _ _).symm
-- #endregion

-- #region whiskers
theorem inside_first {G G' : Functor D E} {F F' : Functor C D} (β : NatTrans G G')
    (α : NatTrans F F') : (whiskerR β F').vcomp (whiskerL G α) = hcomp β α := rfl

theorem outside_first {G G' : Functor D E} {F F' : Functor C D} (β : NatTrans G G')
    (α : NatTrans F F') : (whiskerL G' α).vcomp (whiskerR β F) = hcomp β α :=
  NatTrans.ext fun A => β.naturality (α.app A)

theorem whisker_is_hcomp (G : Functor D E) {F F' : Functor C D} (α : NatTrans F F') :
    hcomp (NatTrans.id G) α = whiskerL G α :=
  NatTrans.ext fun _ => Category.id_comp _
-- #endregion

-- #region spoiler
/-- `Option Unit` has two values, `none` and `some ()`. -/
theorem option_small : ∃ a b : Option Unit, ∀ x, x = a ∨ x = b :=
  ⟨none, some (), fun x => by cases x <;> simp⟩

/-- `List Unit` has more than two: `[]`, `[()]`, `[(), ()]`. -/
theorem list_big : ¬ ∃ a b : List Unit, ∀ x, x = a ∨ x = b := by
  rintro ⟨a, b, h⟩
  rcases h [] with h0 | h0 <;> rcases h [()] with h1 | h1 <;> rcases h [(), ()] with h2 | h2 <;>
    simp_all

theorem inside_then_outside :
    spoiler (Option Unit) (Option.map (first.app Unit) (some [()])) = none := by
  unfold spoiler; rw [ite_eq_left option_small]

theorem outside_then_inside :
    Option.map (first.app Unit) (spoiler (List Unit) (some [()])) = some (some ()) := by
  unfold spoiler; rw [ite_eq_right list_big]; rfl
-- #endregion

-- #region interchange
theorem interchange {F F' F'' : Functor C D} {G G' G'' : Functor D E}
    (α : NatTrans F F') (α' : NatTrans F' F'') (β : NatTrans G G') (β' : NatTrans G' G'') :
    hcomp (β'.vcomp β) (α'.vcomp α) = (hcomp β' α').vcomp (hcomp β α) := by
  apply NatTrans.ext
  intro A
  show (β'.app (F''.obj A) ⊚ β.app (F''.obj A)) ⊚ G.map (α'.app A ⊚ α.app A)
    = (β'.app (F''.obj A) ⊚ G'.map (α'.app A)) ⊚ (β.app (F'.obj A) ⊚ G.map (α.app A))
  calc (β'.app (F''.obj A) ⊚ β.app (F''.obj A)) ⊚ G.map (α'.app A ⊚ α.app A)
      = β'.app (F''.obj A) ⊚ (β.app (F''.obj A) ⊚ G.map (α'.app A)) ⊚ G.map (α.app A) := by
        rw [G.map_comp, Category.assoc, Category.assoc]
    _ = β'.app (F''.obj A) ⊚ (G'.map (α'.app A) ⊚ β.app (F'.obj A)) ⊚ G.map (α.app A) := by
        rw [β.naturality]                    -- the only real step
    _ = _ := by rw [Category.assoc, Category.assoc]
-- #endregion

-- #region hcomp_id
theorem hcomp_id (G : Functor D E) (F : Functor C D) :
    hcomp (NatTrans.id G) (NatTrans.id F) = NatTrans.id (G.comp F) := by
  apply NatTrans.ext
  intro A
  show 𝟙 (G.obj (F.obj A)) ⊚ G.map (𝟙 (F.obj A)) = 𝟙 (G.obj (F.obj A))
  rw [G.map_id, Category.id_comp]
-- #endregion

-- #region hcomp-functor
/-- Composition of functors is itself a functor, from a product of functor categories. -/
def compFunctor : Functor (Functor D E × Functor C D) (Functor C E) where
  obj P := P.1.comp P.2
  map θ := hcomp θ.1 θ.2
  map_id P := hcomp_id P.1 P.2
  map_comp θ' θ := interchange θ.2 θ'.2 θ.1 θ'.1
-- #endregion

-- #region cat-bicategory
/-- A small category, packed up as one thing, so that it can be an object. -/
structure SmallCat where
  Carrier : Type
  str : Category.{0, 0} Carrier

attribute [instance] SmallCat.str

/-- An identity, used as an isomorphism. -/
def Iso.refl {C : Type u} [Category.{u, v} C] (A : C) : Iso A A :=
  ⟨𝟙 A, 𝟙 A, Category.id_comp _, Category.id_comp _⟩

/-- **Cat** is a bicategory whose associators and unitors are all identities. -/
def catBicategory : Bicategory SmallCat where
  Arr C D := Functor C.Carrier D.Carrier
  cells _ _ := functorCategory
  one C := Functor.id C.Carrier
  comp := compFunctor
  assoc H G F := Iso.refl ((H.comp G).comp F)
  left F := Iso.refl F
  right F := Iso.refl F
  assoc_natural {_ _ _ _ h h' g g' f f'} γ β α := by
    apply NatTrans.ext; intro A
    show 𝟙 _ ⊚ (γ.app _ ⊚ h.map (β.app _)) ⊚ h.map (g.map (α.app A))
      = (γ.app _ ⊚ h.map (β.app _ ⊚ g.map (α.app A))) ⊚ 𝟙 _
    rw [Category.id_comp, Category.comp_id, h.map_comp, Category.assoc]
  left_natural {_ _ f f'} α := by
    apply NatTrans.ext; intro A
    show 𝟙 _ ⊚ (𝟙 _ ⊚ α.app A) = α.app A ⊚ 𝟙 _
    rw [Category.id_comp, Category.id_comp, Category.comp_id]
  right_natural {_ _ f f'} α := by
    apply NatTrans.ext; intro A
    show 𝟙 _ ⊚ (α.app A ⊚ f.map (𝟙 A)) = α.app A ⊚ 𝟙 _
    rw [f.map_id, Category.id_comp]
  pentagon k h g f := by
    apply NatTrans.ext; intro A
    show 𝟙 _ ⊚ 𝟙 _ = (𝟙 _ ⊚ k.map (𝟙 _)) ⊚ 𝟙 _ ⊚ (𝟙 _ ⊚ k.map (h.map (g.map (𝟙 (f.obj A)))))
    simp only [Functor.map_id, Category.id_comp]
  triangle g f := by
    apply NatTrans.ext; intro A
    show (𝟙 _ ⊚ g.map (𝟙 _)) ⊚ 𝟙 _ = 𝟙 _ ⊚ g.map (𝟙 (f.obj A))
    simp only [Functor.map_id, Category.id_comp]
-- #endregion

-- #region eckmann_hilton
theorem eckmann_hilton {M : Type} (dot star : M → M → M) (e : M)
    (dot_l : ∀ a, dot e a = a) (dot_r : ∀ a, dot a e = a)
    (star_l : ∀ a, star e a = a) (star_r : ∀ a, star a e = a)
    (interchange : ∀ a b c d, star (dot a b) (dot c d) = dot (star a c) (star b d)) (a b : M) :
    star a b = dot a b ∧ dot a b = dot b a := by
  have h1 : star a b = dot a b := by
    have h := interchange a e e b
    rwa [dot_r, dot_l, star_r, star_l] at h
  have h2 : star a b = dot b a := by
    have h := interchange e a b e
    rwa [dot_l, dot_r, star_l, star_r] at h
  exact ⟨h1, h1.symm.trans h2⟩
-- #endregion

-- #region rel_assoc
theorem relComp_assoc {A B C D : Type} (T : C → D → Prop) (S : B → C → Prop) (R : A → B → Prop) :
    relComp (relComp T S) R = relComp T (relComp S R) := by
  funext a d
  apply propext                             -- equivalent propositions are equal
  constructor
  · rintro ⟨b, r, c, s, t⟩; exact ⟨c, ⟨b, r, s⟩, t⟩
  · rintro ⟨c, ⟨b, r, s⟩, t⟩; exact ⟨b, r, c, s, t⟩
-- #endregion

-- #region table_unit
theorem table_unit {A B : Type} (R : Table A B) (a : A) (b : B) :
    ∃ (to : ((Table.one B).comp R) a b → R a b) (back : R a b → ((Table.one B).comp R) a b),
      (∀ x, back (to x) = x) ∧ (∀ r, to (back r) = r) := by
  refine ⟨fun ⟨b', r, ⟨e⟩⟩ => e ▸ r, fun r => ⟨b, r, ⟨rfl⟩⟩, ?_, fun r => rfl⟩
  rintro ⟨b', r, ⟨e⟩⟩
  cases e
  rfl
-- #endregion

-- #region curry
/-- Fix the first argument of a functor of two arguments. -/
def fixFirst (P : Functor (C × D) E) (A : C) : Functor D E where
  obj X := P.obj (A, X)
  map g := P.map (A := (A, _)) (B := (A, _)) (𝟙 A, g)
  map_id X := P.map_id (A, X)
  map_comp g f := by
    rw [← P.map_comp]
    show P.map (A := (A, _)) (B := (A, _)) (𝟙 A, g ⊚ f)
      = P.map (A := (A, _)) (B := (A, _)) (𝟙 A ⊚ 𝟙 A, g ⊚ f)
    rw [Category.id_comp]

/-- An arrow in the first argument becomes a natural transformation. -/
def fixFirstMap (P : Functor (C × D) E) {A B : C} (f : A ⟶ B) :
    NatTrans (fixFirst P A) (fixFirst P B) where
  app X := P.map (A := (A, X)) (B := (B, X)) (f, 𝟙 X)
  naturality {X Y} g := by
    show P.map (A := (B, X)) (B := (B, Y)) (𝟙 B, g) ⊚ P.map (A := (A, X)) (B := (B, X)) (f, 𝟙 X)
      = P.map (A := (A, Y)) (B := (B, Y)) (f, 𝟙 Y) ⊚ P.map (A := (A, X)) (B := (A, Y)) (𝟙 A, g)
    rw [← P.map_comp, ← P.map_comp]
    show P.map (A := (A, X)) (B := (B, Y)) (𝟙 B ⊚ f, g ⊚ 𝟙 X)
      = P.map (A := (A, X)) (B := (B, Y)) (f ⊚ 𝟙 A, 𝟙 Y ⊚ g)
    rw [Category.id_comp, Category.comp_id, Category.comp_id, Category.id_comp]
-- #endregion

-- #region points
theorem points_groupoid (A : Type u) : IsGroupoid (Points A) := by
  intro a b f
  exact ⟨⟨f.down.symm⟩, rfl, rfl⟩

theorem only_loop {A : Type u} (a : A) (p : a = a) : p = rfl := rfl
-- #endregion

end Cats.L9_2.Solutions
