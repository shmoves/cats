/-
Lecture II 2.1: Limits, higher order functors. Definitions used by the exercises.
-/
import Cats.Hom
import Cats.Limits
import Cats.I.L2_1.Defs
import Cats.II.L1_2.Defs
namespace Cats.II.L2_1
open Cats Cats.I.L2_1 Cats.II.L1_2

universe u u₁ v₁ u₂ v₂

/-! ## The running example: a diagram of three sets -/

-- #region shape
/-- The index category `i → k ← j`: three objects, and two arrows besides the identities. -/
inductive Shape where
  | i | j | k

inductive Step : Shape → Shape → Type where
  | stay (x : Shape) : Step x x      -- the identities
  | a : Step .i .k
  | b : Step .j .k

instance : Category Shape where
  Hom := Step
  id := .stay
  comp                               -- one of the two arrows is always an identity
    | g, .stay _ => g
    | .stay _, f => f
  id_comp f := by cases f <;> rfl
  comp_id _ := rfl
  assoc h g f := by cases f <;> cases g <;> cases h <;> rfl
-- #endregion

-- #region sets
inductive Person where | ana | ben | cem
inductive Shop where | bakery | florist | grocer
inductive City where | oslo | graz

def livesIn : Person → City
  | .ana => .oslo
  | .ben => .oslo
  | .cem => .graz

def isIn : Shop → City
  | .bakery  => .oslo
  | .florist => .graz
  | .grocer  => .graz

/-- The diagram: a functor from the shape to types. -/
def D : Functor Shape Type where
  obj
    | .i => Person
    | .j => Shop
    | .k => City
  map
    | .stay _ => fun x => x
    | .a => livesIn
    | .b => isIn
  map_id _ := rfl
  map_comp g f := by cases f <;> cases g <;> rfl
-- #endregion

-- #region mkCone
/-- Three functions out of `c` whose two walls commute form a cone over `D`. -/
def mkCone {c : Type} (customer : c → Person) (shop : c → Shop) (city : c → City)
    (wallA : ∀ x, livesIn (customer x) = city x) (wallB : ∀ x, isIn (shop x) = city x) :
    Cone D c where
  app
    | .i => customer
    | .j => shop
    | .k => city
  naturality f := by
    cases f with
    | stay x => rfl
    | a => funext x; exact wallA x
    | b => funext x; exact wallB x
-- #endregion

-- #region limit
/-- The matching pairs: a customer and a shop in the same city. -/
def Match : Type := { p : Person × Shop // livesIn p.1 = isIn p.2 }

def proj : Cone D Match :=
  mkCone (fun m => m.val.1) (fun m => m.val.2) (fun m => isIn m.val.2)
    (fun m => m.property) (fun _ => rfl)

theorem proj_isLimit : IsLimit proj where
  factor {c} μ := by
    have wallA : ∀ x, livesIn (μ.app .i x) = μ.app .k x := congrFun (triangle μ .a)
    have wallB : ∀ x, isIn (μ.app .j x) = μ.app .k x := congrFun (triangle μ .b)
    refine ⟨fun x => ⟨(μ.app .i x, μ.app .j x), (wallA x).trans (wallB x).symm⟩, ?_⟩
    apply NatTrans.ext
    intro n
    cases n
    · rfl
    · rfl
    · funext x; exact wallB x
  unique f g h := by
    have customers := congrArg (fun μ => μ.app .i) h
    have shops := congrArg (fun μ => μ.app .j) h
    funext x
    exact Subtype.ext (Prod.ext (congrFun customers x) (congrFun shops x))
-- #endregion

-- #region parcels
inductive Order where | o1 | o2
inductive Parcel where | p1 | p2 | p3

/-- Which order a parcel belongs to. -/
def orderOf : Parcel → Order
  | .p1 => .o1
  | .p2 => .o1
  | .p3 => .o2

/-- A cone with apex `Order`: every order has a customer, a shop and a city. -/
def orders : Cone D Order :=
  mkCone (fun | .o1 => .ana | .o2 => .cem) (fun | .o1 => .bakery | .o2 => .grocer)
    (fun | .o1 => .oslo | .o2 => .graz)
    (fun x => by cases x <;> rfl) (fun x => by cases x <;> rfl)

/-- The same data for parcels, by asking the order. -/
def parcels : Cone D Parcel := orders.precomp orderOf

example : parcels.app .i Parcel.p2 = Person.ana := rfl
example : parcels.app .j Parcel.p3 = Shop.grocer := rfl
-- #endregion

/-! ## The correspondence -/

section
variable {J : Type u₁} [Category.{u₁, v₁} J] {C : Type u₂} [Category.{u₂, v₂} C]

-- #region correspondence
/-- From arrows to cones: compose the arrow with every projection. -/
def toCone {D : Functor J C} {l : C} (π : Cone D l) (c : C) : (c ⟶ l) → Cone D c :=
  fun u => π.precomp u

/-- A cone is a limit cone exactly when, for every `c`, this function is injective and surjective. -/
theorem isLimit_iff {J : Type} [Category.{0, v₁} J] {C : Type u} [Category.{u, 0} C]
    {D : Functor J C} {l : C} (π : Cone D l) :
    IsLimit π ↔ ∀ c : C, Injective (toCone π c) ∧ Surjective (toCone π c) :=
  ⟨fun lim _ => ⟨lim.unique, lim.factor⟩,
   fun h => ⟨fun {c} μ => (h c).2 μ, fun {c} f g => (h c).1 f g⟩⟩
-- #endregion

-- #region ofCone
/-- From cones to arrows: the only arrow that fits. -/
noncomputable def ofCone {D : Functor J C} {l : C} {π : Cone D l} (lim : IsLimit π) {c : C}
    (μ : Cone D c) : c ⟶ l :=
  Classical.choose (lim.factor μ)

theorem toCone_ofCone {D : Functor J C} {l : C} {π : Cone D l} (lim : IsLimit π) {c : C}
    (μ : Cone D c) : toCone π c (ofCone lim μ) = μ :=
  Classical.choose_spec (lim.factor μ)

theorem ofCone_toCone {D : Functor J C} {l : C} {π : Cone D l} (lim : IsLimit π) {c : C}
    (u : c ⟶ l) : ofCone lim (toCone π c u) = u :=
  lim.unique _ _ (toCone_ofCone lim (toCone π c u))
-- #endregion

/-! ## Higher order -/

-- #region delta
/-- `Δ` sends an object `c` to the functor `Δ_c`, and `f` to the family that is `f` everywhere. -/
def delta (J : Type u₁) [Category.{u₁, v₁} J] : Functor C (Functor J C) where
  obj c := Functor.const J c
  map f :=
    { app := fun _ => f
      naturality := fun _ => (Category.id_comp f).trans (Category.comp_id f).symm }
  map_id _ := rfl
  map_comp _ _ := rfl
-- #endregion
end

/-! ## Cones as a functor of the apex -/

section
variable {J : Type} [Category.{0, v₁} J] {C : Type u} [Category.{u, 0} C]

-- #region cone-functor
/-- Cones over `D`, as a functor of the apex. An arrow acts by composing before every component. -/
def cones (D : Functor J C) : Functor (Op C) Type where
  obj c := Cone D c.unop
  map f := fun μ => μ.precomp f
  map_id c := by
    funext μ
    apply NatTrans.ext
    intro j
    exact Category.comp_id (Obj := C) (leg μ j)
  map_comp g f := by
    funext μ
    apply NatTrans.ext
    intro j
    exact (Category.assoc (Obj := C) (leg μ j) f g).symm
-- #endregion

-- #region op-functor
/-- A functor `C → D` is also a functor `Cᵒᵖ → Dᵒᵖ`: the same values, with source and target
    both turned round. -/
def opF {A : Type u₁} [Category.{u₁, v₁} A] {B : Type u₂} [Category.{u₂, v₂} B]
    (F : Functor A B) : Functor (Op A) (Op B) where
  obj x := ⟨F.obj x.unop⟩
  map {x y} f := (F.map (A := y.unop) (B := x.unop) f : F.obj y.unop ⟶ F.obj x.unop)
  map_id x := F.map_id x.unop
  map_comp {x y z} g f := F.map_comp (A := z.unop) (B := y.unop) (X := x.unop) f g
-- #endregion
end

end Cats.II.L2_1
