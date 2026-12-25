/-
Lecture 9.2: compositions of natural transformations, 2-categories, bicategories.
Written from scratch; no Mathlib.
-/
import Cats.NatTrans
import Cats.L2_1.Defs
namespace Cats.L9_2
open Cats

universe u v w u₁ v₁ u₂ v₂ u₃ v₃

variable {C : Type u₁} [Category.{u₁, v₁} C] {D : Type u₂} [Category.{u₂, v₂} D]
  {E : Type u₃} [Category.{u₃, v₃} E]

/-! ## Two containers and three repackagings -/

-- #region containers
def listF : Functor Type Type where
  obj := List
  map f := List.map f
  map_id A := by funext xs; exact List.map_id xs
  map_comp g f := by funext xs; exact (List.map_map (g := g) (f := f) (l := xs)).symm

def optionF : Functor Type Type where
  obj := Option
  map f := Option.map f
  map_id A := by funext m; cases m <;> rfl
  map_comp g f := by funext m; cases m <;> rfl
-- #endregion

-- #region heads
/-- The first element, if there is one. (The lecture's `safeHead`.) -/
def first : NatTrans listF optionF where
  app _ := fun xs => xs.head?
  naturality f := by funext xs; cases xs <;> rfl

/-- `none` becomes the empty list, `some x` a list of length one. -/
def toList : NatTrans optionF listF where
  app _ := fun m => m.toList
  naturality f := by funext m; cases m <;> rfl
-- #endregion

-- #region vertical
/-- `first` after `toList`: from `Option` through `List` back to `Option`. -/
example : (first.vcomp toList).app Nat (some 7) = some 7 := rfl

/-- `toList` after `first`: from `List` through `Option` back to `List`. -/
example : (toList.vcomp first).app Nat [7, 8, 9] = [7] := rfl
-- #endregion

/-! ## Horizontal composition -/

-- #region hcompAt
/-- One component of `β ⋆ α`: first `α` inside (lifted by `G`), then `β` outside. -/
def hcompAt {G G' : Functor D E} {F F' : Functor C D} (β : NatTrans G G') (α : NatTrans F F')
    (A : C) : G.obj (F.obj A) ⟶ G'.obj (F'.obj A) :=
  β.app (F'.obj A) ⊚ G.map (α.app A)
-- #endregion

-- The dedicated reader's exercise. Spoiler: this is one possible proof.
theorem hcompAt_natural {G G' : Functor D E} {F F' : Functor C D} (β : NatTrans G G')
    (α : NatTrans F F') {A B : C} (f : A ⟶ B) :
    G'.map (F'.map f) ⊚ hcompAt β α A = hcompAt β α B ⊚ G.map (F.map f) := by
  unfold hcompAt
  rw [← Category.assoc, β.naturality, Category.assoc, ← G.map_comp, α.naturality, G.map_comp,
    ← Category.assoc]

-- #region hcomp
/-- Horizontal composition: `hcomp β α` is written `β ⋆ α` in the text. -/
def hcomp {G G' : Functor D E} {F F' : Functor C D} (β : NatTrans G G') (α : NatTrans F F') :
    NatTrans (G.comp F) (G'.comp F') where
  app := hcompAt β α
  naturality f := hcompAt_natural β α f
-- #endregion

-- #region horizontal
/-- `first` outside, `first` inside: the first entry of the first row, if there is one. -/
example : (hcomp first first).app Nat [[1, 2], [3, 4]] = some (some 1) := rfl

/-- Outside `Option → List`, inside `List → Option`. -/
example : (hcomp toList first).app Nat (some [1, 2]) = [some 1] := rfl
-- #endregion

-- #region whisker
/-- `G ◁ α`: work inside, leave the outer functor alone. -/
def whiskerL (G : Functor D E) {F F' : Functor C D} (α : NatTrans F F') :
    NatTrans (G.comp F) (G.comp F') where
  app A := G.map (α.app A)
  naturality f := by
    show G.map (F'.map f) ⊚ G.map (α.app _) = G.map (α.app _) ⊚ G.map (F.map f)
    rw [← G.map_comp, α.naturality, G.map_comp]

/-- `β ▷ F`: work outside, on whatever `F` has put in the containers. -/
def whiskerR {G G' : Functor D E} (β : NatTrans G G') (F : Functor C D) :
    NatTrans (G.comp F) (G'.comp F) where
  app A := β.app (F.obj A)
  naturality f := β.naturality (F.map f)
-- #endregion

/-! ## Composition of functors is strict, products of types are not -/

-- #region strict
/-- Composing functors is associative on the nose. Lean only has to unfold the definitions. -/
theorem functor_assoc {B : Type u} [Category.{u, v} B] (H : Functor D E) (G : Functor C D)
    (F : Functor B C) : (H.comp G).comp F = H.comp (G.comp F) := rfl

theorem functor_id_comp (F : Functor C D) : (Functor.id D).comp F = F := rfl
-- #endregion

-- #region reassociate
/-- `(A × B) × C` and `A × (B × C)` are different types. This function moves the brackets... -/
def assocTo {A B C : Type} : (A × B) × C → A × (B × C) := fun p => (p.1.1, (p.1.2, p.2))

/-- ...and this one moves them back. -/
def assocFrom {A B C : Type} : A × (B × C) → (A × B) × C := fun p => ((p.1, p.2.1), p.2.2)

theorem assocFrom_to {A B C : Type} (p : (A × B) × C) : assocFrom (assocTo p) = p := rfl
theorem assocTo_from {A B C : Type} (p : A × (B × C)) : assocTo (assocFrom p) = p := rfl
-- #endregion

/-! ## Bicategories -/

-- #region iso
/-- Two arrows, one each way, whose round trips are identities. -/
structure Iso {C : Type u} [Category.{u, v} C] (A B : C) where
  hom : A ⟶ B
  inv : B ⟶ A
  inv_hom : inv ⊚ hom = 𝟙 A
  hom_inv : hom ⊚ inv = 𝟙 B
-- #endregion

-- #region bicategory-data
/-- What a bicategory consists of. The laws follow separately. -/
structure BicategoryData (Obj : Type u) where
  /-- 1-cells -/
  Arr : Obj → Obj → Type v
  /-- 2-cells and their vertical composition: every `Arr A B` is a category -/
  cells : (A B : Obj) → Category.{v, w} (Arr A B)
  one : (A : Obj) → Arr A A
  /-- horizontal composition, of 1-cells and 2-cells at once: a functor of two arguments -/
  comp : {A B X : Obj} → Functor (Arr B X × Arr A B) (Arr A X)
  /-- associator and unitors: invertible 2-cells where a category has equations -/
  assoc : {A B X Y : Obj} → (h : Arr X Y) → (g : Arr B X) → (f : Arr A B) →
    Iso (comp.obj (comp.obj (h, g), f)) (comp.obj (h, comp.obj (g, f)))
  left  : {A B : Obj} → (f : Arr A B) → Iso (comp.obj (one B, f)) f
  right : {A B : Obj} → (f : Arr A B) → Iso (comp.obj (f, one A)) f
-- #endregion

attribute [instance] BicategoryData.cells

-- #region star
/-- `B.star β α`: horizontal composition of two 2-cells. -/
def BicategoryData.star {Obj : Type u} (𝓑 : BicategoryData.{u, v, w} Obj) {A B X : Obj}
    {g g' : 𝓑.Arr B X} {f f' : 𝓑.Arr A B} (β : g ⟶ g') (α : f ⟶ f') :
    𝓑.comp.obj (g, f) ⟶ 𝓑.comp.obj (g', f') :=
  𝓑.comp.map (A := (g, f)) (B := (g', f')) (β, α)
-- #endregion

-- #region bicategory-laws
/-- The laws. Every equation is between 2-cells, never between 1-cells. -/
structure Bicategory (Obj : Type u) extends BicategoryData.{u, v, w} Obj where
  assoc_natural : ∀ {A B X Y : Obj} {h h' : Arr X Y} {g g' : Arr B X} {f f' : Arr A B}
    (γ : h ⟶ h') (β : g ⟶ g') (α : f ⟶ f'),
    (assoc h' g' f').hom ⊚ toBicategoryData.star (toBicategoryData.star γ β) α
      = toBicategoryData.star γ (toBicategoryData.star β α) ⊚ (assoc h g f).hom
  left_natural : ∀ {A B : Obj} {f f' : Arr A B} (α : f ⟶ f'),
    (left f').hom ⊚ toBicategoryData.star (𝟙 (one B)) α = α ⊚ (left f).hom
  right_natural : ∀ {A B : Obj} {f f' : Arr A B} (α : f ⟶ f'),
    (right f').hom ⊚ toBicategoryData.star α (𝟙 (one A)) = α ⊚ (right f).hom
  pentagon : ∀ {A B X Y Z : Obj} (k : Arr Y Z) (h : Arr X Y) (g : Arr B X) (f : Arr A B),
    (assoc k h (comp.obj (g, f))).hom ⊚ (assoc (comp.obj (k, h)) g f).hom
      = toBicategoryData.star (𝟙 k) (assoc h g f).hom
        ⊚ (assoc k (comp.obj (h, g)) f).hom
        ⊚ toBicategoryData.star (assoc k h g).hom (𝟙 f)
  triangle : ∀ {A B X : Obj} (g : Arr B X) (f : Arr A B),
    toBicategoryData.star (𝟙 g) (left f).hom ⊚ (assoc g (one B) f).hom
      = toBicategoryData.star (right g).hom (𝟙 f)
-- #endregion

/-! ### Relations, with and without memory -/

-- #region rel-comp
/-- A relation answers yes or no. Its composite asks only whether a stopover exists. -/
def relComp {A B C : Type} (S : B → C → Prop) (R : A → B → Prop) : A → C → Prop :=
  fun a c => ∃ b, R a b ∧ S b c
-- #endregion

-- #region table
/-- A timetable: for each `a` and `b`, a type of direct connections. -/
abbrev Table (A B : Type) := A → B → Type

/-- A connection of the composite: a stopover, a first leg and a second leg. -/
def Table.comp {A B C : Type} (S : Table B C) (R : Table A B) : Table A C :=
  fun a c => (b : B) × (R a b × S b c)

/-- The only connection of the identity timetable is staying where you are. -/
def Table.one (A : Type) : Table A A := fun a a' => PLift (a = a')
-- #endregion

-- #region table-assoc
/-- Moves the brackets in a journey with two stopovers. No leg is changed. -/
def Table.assocTo {A B C D : Type} (T : Table C D) (S : Table B C) (R : Table A B) (a : A) (d : D) :
    ((T.comp S).comp R) a d → (T.comp (S.comp R)) a d
  | ⟨b, r, c, s, t⟩ => ⟨c, ⟨b, r, s⟩, t⟩

def Table.assocFrom {A B C D : Type} (T : Table C D) (S : Table B C) (R : Table A B) (a : A) (d : D) :
    (T.comp (S.comp R)) a d → ((T.comp S).comp R) a d
  | ⟨c, ⟨b, r, s⟩, t⟩ => ⟨b, r, c, s, t⟩
-- #endregion

-- #region table-cells
/-- A 2-cell `R ⟶ R'` turns every connection of `R` into one of `R'` with the same ends. -/
instance tableCells (A B : Type) : Category (Table A B) where
  Hom R R' := ∀ a b, R a b → R' a b
  id _ := fun _ _ r => r
  comp β α := fun a b r => β a b (α a b r)
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl
-- #endregion

-- #region table-bicategory
def tables : Bicategory Type where
  Arr := Table
  cells := tableCells
  one := Table.one
  comp := {
    obj := fun P => P.1.comp P.2
    map := fun θ a c ⟨b, r, s⟩ => ⟨b, θ.2 a b r, θ.1 b c s⟩
    map_id := fun _ => rfl
    map_comp := fun _ _ => rfl }
  assoc T S R := ⟨T.assocTo S R, T.assocFrom S R, rfl, rfl⟩
  left R := {
    hom := fun a _ ⟨_, r, ⟨e⟩⟩ => e ▸ r
    inv := fun _ b r => ⟨b, r, ⟨rfl⟩⟩
    inv_hom := by funext a b ⟨b', r, ⟨e⟩⟩; cases e; rfl
    hom_inv := rfl }
  right R := {
    hom := fun _ b ⟨_, ⟨e⟩, r⟩ => e ▸ r
    inv := fun a _ r => ⟨a, ⟨rfl⟩, r⟩
    inv_hom := by funext a b ⟨a', ⟨e⟩, r⟩; cases e; rfl
    hom_inv := rfl }
  assoc_natural _ _ _ := rfl
  left_natural α := by funext a b ⟨b', r, ⟨e⟩⟩; cases e; rfl
  right_natural α := by funext a b ⟨a', ⟨e⟩, r⟩; cases e; rfl
  pentagon _ _ _ _ := rfl
  triangle g f := by funext a c ⟨b, r, b', ⟨e⟩, s⟩; cases e; rfl
-- #endregion

-- #region times-bicategory
/-- One object, types as 1-cells, `×` as their composition, functions as 2-cells. -/
def times : Bicategory Unit where
  Arr _ _ := Type
  cells _ _ := typeCategory
  one _ := Unit
  comp := {
    obj := fun P => P.1 × P.2
    map := fun θ p => (θ.1 p.1, θ.2 p.2)
    map_id := fun _ => rfl
    map_comp := fun _ _ => rfl }
  assoc _ _ _ := ⟨assocTo, assocFrom, rfl, rfl⟩
  left _ := ⟨fun p => p.2, fun a => ((), a), rfl, rfl⟩
  right _ := ⟨fun p => p.1, fun a => (a, ()), rfl, rfl⟩
  assoc_natural _ _ _ := rfl
  left_natural _ := rfl
  right_natural _ := rfl
  pentagon _ _ _ _ := rfl
  triangle _ _ := rfl
-- #endregion

/-! ### Groupoids -/

-- #region groupoid
/-- A groupoid: a category in which every arrow is an isomorphism. -/
def IsGroupoid (C : Type u) [Category.{u, v} C] : Prop :=
  ∀ {A B : C} (f : A ⟶ B), Cats.L2_1.IsIso f
-- #endregion

-- #region points
/-- The elements of a type, seen as objects. An arrow `a ⟶ b` is a proof of `a = b`. -/
structure Points (A : Type u) where
  pt : A

instance {A : Type u} : Category.{u, 0} (Points A) where
  Hom a b := PLift (a.pt = b.pt)
  id _ := ⟨rfl⟩
  comp g f := ⟨f.down.trans g.down⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl
-- #endregion

/-! ### A family of functions that is not natural -/

-- #region spoiler
/-- Ad hoc on purpose: it looks at the type. If `X` has at most two values, the content is thrown
away. For every other type nothing happens. (`Classical` lets us decide by cases without an algorithm.) -/
noncomputable def spoiler (X : Type) : Option X → Option X :=
  open Classical in
  if ∃ a b : X, ∀ x, x = a ∨ x = b then fun _ => none else fun m => m
-- #endregion

end Cats.L9_2
