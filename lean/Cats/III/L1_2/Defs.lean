/-
Lecture III 1.2: Overview, part 2. Definitions used by the exercises.
Pullbacks are in `Cats/II/L3_1/Defs.lean`, relations in `Cats/I/L9_2/Defs.lean`, whiskering in `Cats/Horizontal.lean`.
-/
import Cats.Limits
import Cats.Horizontal
import Cats.Adjunction
import Cats.I.L3_1.Defs
import Cats.I.L9_2.Defs
import Cats.II.L3_1.Defs
namespace Cats.III.L1_2
open Cats Cats.I.L3_1 Cats.II.L3_1

universe u₁ v₁ u₂ v₂ u₃ v₃

/-! ## Polymorphic functions as tuples -/

-- #region tiny
/-- A universe with two types only. -/
inductive Tiny | one | two

/-- The type that a name stands for. -/
def Tiny.Ty : Tiny → Type
  | .one => Unit
  | .two => Bool

/-- One function for each of the two types: a pair of functions. -/
def Tuple : Type := (t : Tiny) → t.Ty × t.Ty → t.Ty

/-- The two entries are chosen separately. -/
def both : Tuple
  | .one => fun _ => ()
  | .two => fun (x, y) => x && y
-- #endregion

-- #region handlers
/-- One handler for each index, used as one function on the sum. -/
def handle {J X : Type} {A : J → Type} (h : (j : J) → A j → X) : (j : J) × A j → X :=
  fun ⟨j, x⟩ => h j x

/-- And back: the handler for `j` is the function, used on values with the tag `j`. -/
def handlers {J X : Type} {A : J → Type} (g : (j : J) × A j → X) : (j : J) → A j → X :=
  fun j x => g ⟨j, x⟩
-- #endregion

-- #region size
/-- A family with one entry for every type is itself a large thing: it lives one level up. -/
example : Type 1 := (A : Type) → A → List A
-- #endregion

/-! ## Kan extensions -/

section
variable {I : Type u₁} [Category.{u₁, v₁} I] {A : Type u₂} [Category.{u₂, v₂} A]
  {C : Type u₃} [Category.{u₃, v₃} C]

-- #region is-ran
/-- `R` with `ε` is a right Kan extension of `D` along `K`: every `α : G ∘ K ⇒ D`
is `ε` after `σ ⋆ K`, for exactly one `σ : G ⇒ R`. -/
structure IsRan (K : Functor I A) (D : Functor I C) (R : Functor A C)
    (ε : NatTrans (R.comp K) D) : Prop where
  factor : ∀ {G : Functor A C} (α : NatTrans (G.comp K) D),
    ∃ σ : NatTrans G R, ε.vcomp (whiskerRight σ K) = α
  unique : ∀ {G : Functor A C} (σ τ : NatTrans G R),
    ε.vcomp (whiskerRight σ K) = ε.vcomp (whiskerRight τ K) → σ = τ
-- #endregion
end

section
variable {C : Type u₁} [Category.{u₁, v₁} C] {D : Type u₂} [Category.{u₂, v₂} D]
  {E : Type u₃} [Category.{u₃, v₃} E]

/-- Along a right adjoint `R`, the right Kan extension of `F` is `F ∘ L`.
`F = Id` gives the left adjoint, `F = R` the monad `R ∘ L`. -/
theorem ran_along_right {L : Functor C D} {R : Functor D C} (adj : Adjunction L R) (F : Functor D E) :
    IsRan R F (F.comp L) (whiskerLeft F adj.counit) where
  factor {G} α := by
    refine ⟨(whiskerRight α L).vcomp (whiskerLeft G adj.unit), NatTrans.ext fun d => ?_⟩
    exact (Category.assoc _ _ _).symm.trans <|
      (congrArg (· ⊚ G.map (adj.unit.app (R.obj d))) (α.naturality (adj.counit.app d))).trans <|  -- α is natural
      (Category.assoc _ _ _).trans <|
      (congrArg (α.app d ⊚ ·) ((G.map_comp _ _).symm.trans
        ((congrArg G.map (adj.triangle_right d)).trans (G.map_id _)))).trans <|                  -- a triangle
      Category.comp_id _
  unique {G} σ τ e := by
    -- `ρ` can be computed from `(F ⋆ ε) · (ρ ⋆ R)`, so it is determined by it
    have back : ∀ (ρ : NatTrans G (F.comp L)) (c : C),
        ((whiskerLeft F adj.counit).vcomp (whiskerRight ρ R)).app (L.obj c) ⊚ G.map (adj.unit.app c)
          = ρ.app c := fun ρ c =>
      (Category.assoc _ _ _).trans <|
      (congrArg (F.map (adj.counit.app (L.obj c)) ⊚ ·) (ρ.naturality (adj.unit.app c)).symm).trans <|
      (Category.assoc _ _ _).symm.trans <|
      (congrArg (· ⊚ ρ.app c) ((F.map_comp _ _).symm.trans
        ((congrArg F.map (adj.triangle_left c)).trans (F.map_id _)))).trans <|                   -- the other triangle
      Category.id_comp _
    exact NatTrans.ext fun c => (back σ c).symm.trans
      ((congrArg (fun ν => ν.app (L.obj c) ⊚ G.map (adj.unit.app c)) e).trans (back τ c))
end

-- #region point
/-- The category with one object and one arrow. -/
inductive Pt | it

instance : Category Pt where
  Hom _ _ := Unit
  id _ := ()
  comp _ _ := ()
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- The only functor from `J` to it: forget everything. -/
def forget (J : Type u₁) [Category.{u₁, v₁} J] : Functor J Pt where
  obj _ := .it
  map _ := ()
  map_id _ := rfl
  map_comp _ _ := rfl
-- #endregion

-- #region best-below
/-- In orders: `R a` is the greatest value that is below `D i` for every `i` with `a ≤ K i`. -/
def IsRanOrder {I A C : Type} (leA : A → A → Prop) (leC : C → C → Prop)
    (K : I → A) (D : I → C) (R : A → C) : Prop :=
  ∀ a, (∀ i, leA a (K i) → leC (R a) (D i)) ∧
    ∀ c, (∀ i, leA a (K i) → leC c (D i)) → leC c (R a)
-- #endregion

-- #region power
/-- `a ↦ d ^ (k ^ a)`: wait for a way to turn an `a` into a `k`, then give a `d`. -/
def power (k d : Type) : Functor Type Type where
  obj a := (a → k) → d
  map f := fun u c => u (fun x => c (f x))
  map_id _ := rfl
  map_comp _ _ := rfl
-- #endregion

-- #region generalise
/-- From one function at the type `k` to a function at every type. -/
def generalise {k d : Type} {G : Functor Type Type} (h : G.obj k → d) : NatTrans G (power k d) where
  app _ := fun xs c => h (G.map c xs)
  naturality {a b} f := by
    funext xs c
    show h (G.map (fun x => c (f x)) xs) = h (G.map c (G.map f xs))
    exact congrArg h (congrFun (G.map_comp (A := a) (B := b) (X := k) c f) xs)

/-- And back: use it at `k`, and change nothing. -/
def specialise {k d : Type} {G : Functor Type Type} (α : NatTrans G (power k d)) : G.obj k → d :=
  fun xs => α.app k xs (fun x => x)
-- #endregion

-- #region sum-by
def list : Functor Type Type where
  obj := List
  map := List.map
  map_id _ := by funext xs; exact List.map_id xs
  map_comp g f := by
    funext xs
    exact (List.map_map (g := g) (f := f) (l := xs)).symm

def sum : List Nat → Nat := List.foldr (· + ·) 0

/-- `sumBy` is what `sum` becomes: it adds up *anything*, once you say how to read it as a number. -/
def sumBy {A : Type} (xs : List A) (price : A → Nat) : Nat :=
  (generalise (G := list) sum).app A xs price

example : sumBy ["tea", "milk"] String.length = 7 := by decide
-- #endregion

/-! ## Sub-objects -/

-- #region truth
/-- The arrow `true` from the one-element type. -/
def yes : Unit → Bool := fun _ => true

/-- In Lean the type of truth values is `Prop`. -/
def holds : Unit → Prop := fun _ => True

/-- The question that belongs to `m`: "is `y` hit by `m`?" -/
def hit {S A : Type} (m : S → A) : A → Prop := fun y => ∃ x, m x = y
-- #endregion

-- #region stages
/-- A set today, a set tomorrow, and where everybody goes overnight. -/
structure Stages where
  today    : Type
  tomorrow : Type
  step     : today → tomorrow

/-- An arrow: a function for today and one for tomorrow. It does not matter whether you
use it before or after the night. -/
@[ext] structure StageMap (X Y : Stages) where
  now    : X.today → Y.today
  later  : X.tomorrow → Y.tomorrow
  square : ∀ x, later (X.step x) = Y.step (now x)

/-- A sub-object: members today, members tomorrow. Who is a member stays one. -/
@[ext] structure Part (X : Stages) where
  today    : X.today → Bool
  tomorrow : X.tomorrow → Bool
  stays    : ∀ x, today x = true → tomorrow (X.step x) = true
-- #endregion

-- #region omega
inductive When | now | later | never

/-- The truth values: three today, two tomorrow. Overnight, `later` comes true. -/
def Omega : Stages where
  today := When
  tomorrow := Bool
  step | .now => true | .later => true | .never => false

/-- From "member today?" and "member tomorrow?" to one answer. -/
def since : Bool → Bool → When
  | true, _ => .now
  | false, true => .later
  | false, false => .never

/-- The question of a part: since when is `x` a member? -/
def Part.ask {X : Stages} (S : Part X) : StageMap X Omega where
  now x := since (S.today x) (S.tomorrow (X.step x))
  later := S.tomorrow
  square x := by
    have := S.stays x
    cases h : S.today x <;> cases k : S.tomorrow (X.step x) <;> simp_all [Omega, since]

/-- The part of an arrow into `Omega`: everything that is sent to "true". -/
def StageMap.part {X : Stages} (χ : StageMap X Omega) : Part X where
  today x := match χ.now x with | .now => true | _ => false
  tomorrow := χ.later
  stays x h := by
    rw [χ.square]
    cases k : χ.now x <;> simp_all [Omega]
-- #endregion

/-! ## Enriched categories over an order -/

-- #region monoidal-order
/-- An order whose elements can be combined. This is a monoidal category with at most one arrow
between two objects, so the laws of the tensor need no diagrams. -/
structure MonoidalOrder (V : Type) where
  le     : V → V → Prop
  refl   : ∀ x, le x x
  trans  : ∀ {x y z}, le x y → le y z → le x z
  tensor : V → V → V
  unit   : V
  mono   : ∀ {x x' y y'}, le x x' → le y y' → le (tensor x y) (tensor x' y')
  assoc  : ∀ x y z, tensor (tensor x y) z = tensor x (tensor y z)
  unit_left  : ∀ x, tensor unit x = x
  unit_right : ∀ x, tensor x unit = x
-- #endregion

-- #region enriched
/-- A category enriched in `M`. In place of a set of arrows there is one element of `V`. -/
structure Enriched {V : Type} (M : MonoidalOrder V) (O : Type) where
  hom  : O → O → V
  id   : ∀ a, M.le M.unit (hom a a)
  comp : ∀ a b c, M.le (M.tensor (hom b c) (hom a b)) (hom a c)
-- #endregion

-- #region two-orders
/-- Yes or no. An arrow `x → y` means "`x` implies `y`". -/
def yesNo : MonoidalOrder Bool where
  le x y := x = true → y = true
  refl _ := fun h => h
  trans f g := fun h => g (f h)
  tensor := and
  unit := true
  mono {x x' y y'} f g := by cases x <;> cases y <;> simp_all
  assoc := Bool.and_assoc
  unit_left := Bool.true_and
  unit_right := Bool.and_true

/-- Minutes. An arrow `x → y` means "`x` minutes are enough for something that takes `y`". -/
def minutes : MonoidalOrder Nat where
  le x y := y ≤ x
  refl := Nat.le_refl
  trans f g := Nat.le_trans g f
  tensor := (· + ·)
  unit := 0
  mono f g := Nat.add_le_add f g
  assoc := Nat.add_assoc
  unit_left := Nat.zero_add
  unit_right := Nat.add_zero
-- #endregion

-- #region one-algorithm
/-- What an algorithm needs: choose the better of two values, join two steps, and the
values for "nothing to do" and "no way". -/
structure Choice (V : Type) where
  better : V → V → V
  along  : V → V → V
  start  : V
  noWay  : V

/-- The best way from `a` to `c` with one stop in between (staying where you are counts as a step). -/
def withStop {V : Type} {n : Nat} (S : Choice V) (w : Fin n → Fin n → V) : Fin n → Fin n → V :=
  fun a c => (List.finRange n).foldr (fun b best => S.better (S.along (w b c) (w a b)) best) S.noWay

def reach : Choice Bool := ⟨or, and, true, false⟩

/-- `none` stands for "infinitely far". -/
def fastest : Choice (Option Nat) where
  better
    | some x, some y => some (min x y)
    | some x, none => some x
    | none, y => y
  along
    | some x, some y => some (x + y)
    | _, _ => none
  start := some 0
  noWay := none
-- #endregion

-- #region one-algorithm-run
/-- Three places. Direct links: 0 to 1 in 5 minutes, 1 to 2 in 10 minutes, 0 to 2 in 30. -/
def links : Fin 3 → Fin 3 → Option Nat
  | 0, 0 => some 0 | 0, 1 => some 5 | 0, 2 => some 30
  | 1, 1 => some 0 | 1, 2 => some 10
  | 2, 2 => some 0
  | _, _ => none

example : withStop fastest links 0 2 = some 15 := by decide
example : withStop reach (fun a c => (links a c).isSome) 0 2 = true := by decide
example : withStop reach (fun a c => (links a c).isSome) 2 0 = false := by decide
-- #endregion

/-! ## Adjunctions between relations -/

-- #region rel-adjunction
/-- An adjunction in the 2-category of relations. The 2-cells are implications,
so the unit and the counit are two statements, and the triangle identities hold by themselves. -/
structure RelAdj {A B : Type} (R : A → B → Prop) (S : B → A → Prop) : Prop where
  unit   : ∀ a a', a = a' → I.L9_2.relComp S R a a'
  counit : ∀ b b', I.L9_2.relComp R S b b' → b = b'
-- #endregion

end Cats.III.L1_2
