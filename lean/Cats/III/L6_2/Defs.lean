/-
Lecture III 6.2: Ends. Definitions used by the chapter and the exercises.
The shared file `Cats/End.lean` has `Prof`, `Wedge`, `End` and `End.universal`.
-/
import Cats.End
import Cats.I.L3_1.Defs
import Cats.II.L3_1.Defs
import Cats.III.L6_1.Defs
namespace Cats.III.L6_2
open Cats

universe u w

variable {C : Type u} [Category.{u, 0} C]

/-! ## The diagonal, and the ways to and from it -/

-- #region ways
/-- One arrow `f : a ⟶ b`, four functions: two leave the diagonal, two arrive on it. -/
example (P : Prof C) {a b : C} (f : a ⟶ b) : P.at a a → P.at a b := P.rmap f
example (P : Prof C) {a b : C} (f : a ⟶ b) : P.at b b → P.at a b := P.lmap f
example (P : Prof C) {a b : C} (f : a ⟶ b) : P.at b a → P.at a a := P.lmap f
example (P : Prof C) {a b : C} (f : a ⟶ b) : P.at b a → P.at b b := P.rmap f
-- #endregion

-- #region laws
/-- The laws of a profunctor, written with `dimap` (see III 6.1). -/
theorem dimap_id (P : Prof C) {a b : C} (r : P.at a b) : P.dimap (𝟙 a) (𝟙 b) r = r :=
  III.L6_1.ProfBetween.dimap_id P r

theorem dimap_comp (P : Prof C) {a a' a'' b b' b'' : C} (f : a' ⟶ a) (f' : a'' ⟶ a')
    (g : b ⟶ b') (g' : b' ⟶ b'') (r : P.at a b) :
    P.dimap f' g' (P.dimap f g r) = P.dimap (f ⊚ f') (g' ⊚ g) r :=
  III.L6_1.ProfBetween.dimap_comp P f f' g g' r

theorem rmap_lmap (P : Prof C) {a a' b b' : C} (f : a' ⟶ a) (g : b ⟶ b') (r : P.at a b) :
    P.rmap g (P.lmap f r) = P.dimap f g r := III.L6_1.ProfBetween.rmap_lmap P f g r

theorem lmap_rmap (P : Prof C) {a a' b b' : C} (f : a' ⟶ a) (g : b ⟶ b') (r : P.at a b) :
    P.lmap f (P.rmap g r) = P.dimap f g r := III.L6_1.ProfBetween.lmap_rmap P f g r
-- #endregion

/-! ## Round trips -/

section
open Cats.I.L2_1 (Two up)
open Cats.III.L6_1 (ferries Ferry Journey)

-- #region trips
/-- The ferries of 6.1, now with one pair of towns: `lo` is Ash, `hi` is Birch. -/
def trips : Prof Two := ferries

/-- From Ash and back to Ash: first the road, then a ferry that goes from Birch to Ash. -/
def ashRed  : trips.at .lo .lo := ⟨.red,  up, 𝟙 _⟩
def ashBlue : trips.at .lo .lo := ⟨.blue, up, 𝟙 _⟩

/-- From Birch and back to Birch: first the ferry, then the road. -/
def birchRed  : trips.at .hi .hi := ⟨.red,  𝟙 _, up⟩
def birchBlue : trips.at .hi .hi := ⟨.blue, 𝟙 _, up⟩

/-- Prolonged to a journey from Ash to Birch, the two red round trips are the same journey. -/
example : trips.rmap up ashRed = trips.lmap up birchRed := rfl

/-- Red from Ash and blue from Birch are not. -/
theorem red_blue : trips.rmap up ashRed ≠ trips.lmap up birchBlue :=
  fun h => nomatch congrArg Journey.ferry h
-- #endregion

-- #region red-round
/-- The arrows of `Two` are the road and the identities, and identities ask for nothing. -/
def fitTwo (P : Prof Two) (x : P.at .lo .lo) (y : P.at .hi .hi)
    (h : P.rmap up x = P.lmap up y) : End P :=
  ⟨fun | .lo => x | .hi => y, fun {a b} f => match a, b, f with
    | .lo, .lo, _ => rfl
    | .hi, .hi, _ => rfl
    | .lo, .hi, _ => h
    | .hi, .lo, f => f.down.elim⟩

/-- An element of the end: a round trip for every town, and they fit. -/
def redRound : End trips := fitTwo trips ashRed birchRed rfl
def blueRound : End trips := fitTwo trips ashBlue birchBlue rfl
-- #endregion
end

/-! ## One object: the centre of a monoid -/

section
open Cats.I.L3_1 (Monoid)

-- #region centre
/-- The elements that commute with every element. -/
def Centre (M : Monoid) : Type := { x : M.Carrier // ∀ m, M.mul m x = M.mul x m }

/-- The end of the hom-functor of a monoid, seen as a category with one object. -/
def HomEnd (M : Monoid) : Type := letI := M.toCategory; End (homProf Unit)

def HomEnd.toCentre {M : Monoid} (x : HomEnd M) : Centre M :=
  ⟨x.1 (), fun m =>
    -- the wedge condition for the arrow m, with the two units still in it
    have h : M.mul m (M.mul (x.1 ()) M.one) = M.mul M.one (M.mul (x.1 ()) m) := x.2 m
    (congrArg (M.mul m) (M.mul_one _)).symm.trans (h.trans (M.one_mul _))⟩

def Centre.toEnd {M : Monoid} (x : Centre M) : HomEnd M :=
  ⟨fun _ => x.1, fun m => by
    show M.mul m (M.mul x.1 M.one) = M.mul M.one (M.mul x.1 m)
    rw [M.mul_one, M.one_mul]; exact x.2 m⟩

example (M : Monoid) (x : Centre M) : x.toEnd.toCentre = x := rfl
example (M : Monoid) (x : HomEnd M) : x.toCentre.toEnd = x := rfl
-- #endregion
end

/-! ## The category of wedges -/

-- #region wedge-hom
/-- An arrow of wedges: a function between the apexes that respects every leg. -/
def WedgeHom {P : Prof C} {S T : Type} (V : Wedge P S) (W : Wedge P T) : Type :=
  { h : S → T // ∀ a s, W.leg a (h s) = V.leg a s }

def WedgeHom.id {P : Prof C} {S : Type} (V : Wedge P S) : WedgeHom V V := ⟨fun s => s, fun _ _ => rfl⟩

def WedgeHom.comp {P : Prof C} {S T U : Type} {V : Wedge P S} {W : Wedge P T} {X : Wedge P U}
    (k : WedgeHom W X) (h : WedgeHom V W) : WedgeHom V X :=
  ⟨fun s => k.1 (h.1 s), fun a s => (k.2 a (h.1 s)).trans (h.2 a s)⟩
-- #endregion

/-! ## Limits are ends -/

-- #region of-functor
/-- A functor, seen as a profunctor that ignores its left side. -/
def ofFunctor (D : Functor C Type) : Prof C where
  obj x := D.obj x.2
  map φ := D.map φ.2
  map_id x := D.map_id x.2
  map_comp ψ φ := D.map_comp ψ.2 φ.2

/-- Its wedge condition is the wall of a cone: carrying `x a` along `f` gives `x b`. -/
theorem ofFunctor_fits (D : Functor C Type) {a b : C} (f : a ⟶ b) (x : D.obj a) (y : D.obj b) :
    ((ofFunctor D).rmap f x = (ofFunctor D).lmap f y) ↔ D.map f x = y := by
  show (D.map f x = D.map (𝟙 b) y) ↔ _
  rw [D.map_id]; exact Iff.rfl
-- #endregion

/-! ## The end as an equaliser -/

section
variable {J : Type} [Category.{0, 0} J]
open Cats.II.L3_1 (Agree)

-- #region equaliser
/-- One entry for every object. -/
abbrev Diag (P : Prof J) : Type := (a : J) → P.at a a
/-- One entry for every arrow. -/
abbrev OffDiag (P : Prof J) : Type := (a b : J) → (a ⟶ b) → P.at a b

def viaSource (P : Prof J) (x : Diag P) : OffDiag P := fun a _ f => P.rmap f (x a)
def viaTarget (P : Prof J) (x : Diag P) : OffDiag P := fun _ b f => P.lmap f (x b)

/-- The end is the set on which these two functions agree. -/
def endToAgree {P : Prof J} (x : End P) : Agree (viaSource P) (viaTarget P) :=
  ⟨x.1, funext fun _ => funext fun _ => funext fun f => x.2 f⟩

def agreeToEnd {P : Prof J} (x : Agree (viaSource P) (viaTarget P)) : End P :=
  ⟨x.1, fun {a b} f => congrFun (congrFun (congrFun x.2 a) b) f⟩

example (P : Prof J) (x : End P) : agreeToEnd (endToAgree x) = x := rfl
example (P : Prof J) (x : Agree (viaSource P) (viaTarget P)) : endToAgree (agreeToEnd x) = x := rfl
-- #endregion
end

/-! ## All types -/

-- #region forall-size
/-- One function `A → A` for every type: the product. Nothing ties the entries together. -/
def AllEndos : Type 1 := (A : Type) → A → A

/-- The end asks for more, and lives on the same floor. -/
example : Type 1 := End (homProf Type)
-- #endregion

-- #region poly-id
/-- One formula for all types. -/
def polyId : (A : Type) → A → A := fun _ x => x

/-- Here the condition holds by computation, and Lean wants to see that. -/
def idWedge : End (homProf Type) := ⟨polyId, fun _ => rfl⟩
-- #endregion

-- #region only-id
/-- The end contains nothing else. The arrow used is `fun _ => x`, from the one-element type. -/
theorem only_id (x : End (homProf Type)) : x = idWedge := by
  apply Subtype.ext
  funext A y
  -- the wedge condition for `Unit → A`, at the value `()`
  have h : y = x.1 A y := congrFun (x.2 (a := Unit) (b := A) (fun _ => y)) ()
  exact h.symm
-- #endregion

-- #region ad-hoc
open Classical in
/-- An ad hoc family: negation at `Bool`, and the identity at every other type.
`h ▸ x` moves `x` along the equation `h` between two types. -/
noncomputable def adHoc : AllEndos := fun A x =>
  if h : A = Bool then h ▸ (!(h ▸ x : Bool)) else x

theorem adHoc_bool (b : Bool) : adHoc Bool b = !b := by simp [adHoc]

/-- It is an element of the product, and not of the end. -/
theorem adHoc_not_end : ¬ ∃ x : End (homProf Type), x.1 = adHoc := by
  rintro ⟨x, h⟩
  have := congrFun (congrFun h Bool) true
  rw [only_id x, adHoc_bool] at this
  exact nomatch (this : true = false)
-- #endregion

/-! ## Dinatural transformations -/

-- #region dinat
/-- One function for every object, between the diagonal entries.
For every `f : a ⟶ b`, the two ways round the hexagon from `P b a` to `Q a b` agree. -/
structure DinatTrans (P Q : Prof C) where
  app : (a : C) → P.at a a → Q.at a a
  dinatural : ∀ {a b : C} (f : a ⟶ b) (r : P.at b a),
    Q.rmap f (app a (P.lmap f r)) = Q.lmap f (app b (P.rmap f r))
-- #endregion

-- #region nat-dinat
/-- Every natural transformation gives a dinatural one: keep the components on the diagonal. -/
def diagonalOf {P Q : Prof C} (α : NatTrans P Q) : DinatTrans P Q where
  app a := α.app (⟨a⟩, a)
  dinatural {a b} f r := by
    have sq : III.L6_1.SquarePair P Q (fun c d => α.app (⟨c⟩, d)) := III.L6_1.pair_of_nat α
    calc Q.rmap f (α.app (⟨a⟩, a) (P.lmap f r))
        = Q.rmap f (Q.lmap f (α.app (⟨b⟩, a) r)) := congrArg _ (sq f (𝟙 a) r)     -- left square
      _ = Q.dimap f f (α.app (⟨b⟩, a) r)         := rmap_lmap Q f f _             -- diamond of Q
      _ = Q.lmap f (Q.rmap f (α.app (⟨b⟩, a) r)) := (lmap_rmap Q f f _).symm      -- diamond of Q
      _ = Q.lmap f (α.app (⟨b⟩, b) (P.rmap f r)) := (congrArg _ (sq (𝟙 b) f r)).symm  -- right square
-- #endregion

-- #region const-prof
/-- The constant profunctor: the same set everywhere, and nothing changes it. -/
def constProf (C : Type u) [Category.{u, 0} C] (S : Type) : Prof C where
  obj _ := S
  map _ := fun s => s
  map_id _ := rfl
  map_comp _ _ := rfl
-- #endregion

-- #region wedge-dinat
/-- The homework of the lecture. The two hexagons are the same equation, so there is nothing to prove. -/
def wedgeToDinat {P : Prof C} {S : Type} (W : Wedge P S) : DinatTrans (constProf C S) P where
  app := W.leg
  dinatural f s := W.wedge f s

def dinatToWedge {P : Prof C} {S : Type} (α : DinatTrans (constProf C S) P) : Wedge P S where
  leg := α.app
  wedge f s := α.dinatural f s

example (P : Prof C) (S : Type) (W : Wedge P S) : dinatToWedge (wedgeToDinat W) = W := rfl
example (P : Prof C) (S : Type) (α : DinatTrans (constProf C S) P) :
    wedgeToDinat (dinatToWedge α) = α := rfl
-- #endregion

-- #region twice
/-- "Do it twice", for every type. -/
def twice : DinatTrans (homProf Type) (homProf Type) where
  app _ h := fun x => h (h x)
  dinatural _ _ := rfl

/-- No natural transformation has these components on the diagonal. -/
theorem twice_not_natural : ¬ ∃ α : NatTrans (homProf Type) (homProf Type),
    diagonalOf α = twice := by
  rintro ⟨α, h⟩
  have diag : ∀ k : Bool → Bool, α.app (⟨Bool⟩, Bool) k = fun x => k (k x) :=
    fun k => congrFun (congrFun (congrArg DinatTrans.app h) Bool) k
  -- the square for (id, not), starting with id: it says `not ∘ not = not ∘ id`
  have sq : α.app (⟨Bool⟩, Bool) (fun x => !x) = fun x => !(α.app (⟨Bool⟩, Bool) (fun x => x) x) :=
    III.L6_1.pair_of_nat α (c := Bool) (c' := Bool) (d := Bool) (d' := Bool)
      (fun x => x) (fun x => !x) (fun x => x)
  rw [diag, diag] at sq
  exact nomatch congrFun sq true
-- #endregion

-- #region tests
/-- Tests on the left object. The right object is ignored. -/
def tests : Prof Type where
  obj x := x.1.unop → Bool
  map φ := fun p a => p (φ.1 a)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Functions from lists to lists. -/
def onLists : Prof Type where
  obj x := List x.1.unop → List x.2
  map φ := fun h xs => (h (xs.map φ.1)).map φ.2
  map_id x := by funext h xs; show (h (xs.map fun a => a)).map (fun b => b) = h xs; simp
  map_comp ψ φ := by
    funext h xs
    show (h (xs.map fun a => φ.1 (ψ.1 a))).map (fun b => ψ.2 (φ.2 b))
       = ((h ((xs.map ψ.1).map φ.1)).map φ.2).map ψ.2
    rw [List.map_map, List.map_map]; rfl
-- #endregion

-- #region or-not
/-- "`B`, or not `A`". On the diagonal: "`A`, or not `A`". -/
def orNot : Prof Type where
  obj x := x.2 ⊕ (x.1.unop → Empty)
  map φ
    | .inl b => .inl (φ.2 b)
    | .inr no => .inr fun a => no (φ.1 a)
  map_id _ := by funext s; cases s <;> rfl
  map_comp _ _ := by funext s; cases s <;> rfl
-- #endregion

-- #region between
/-- Functions from `P`, with its two places exchanged, to `Q`. -/
def between (P Q : Prof C) : Prof C where
  obj x := P.at x.2 x.1.unop → Q.at x.1.unop x.2
  map {x y} φ := fun t r =>
    Q.dimap (a := x.1.unop) (a' := y.1.unop) φ.1 φ.2 (t (P.dimap (b := y.1.unop) (b' := x.1.unop) φ.2 φ.1 r))
  map_id x := by
    funext t r
    show Q.dimap (𝟙 x.1.unop) (𝟙 x.2) (t (P.dimap (𝟙 x.2) (𝟙 x.1.unop) r)) = t r
    rw [dimap_id, dimap_id]
  map_comp {x y z} ψ φ := by
    funext t r
    show Q.dimap (Category.comp (Obj := C) φ.1 ψ.1) (ψ.2 ⊚ φ.2)
          (t (P.dimap (ψ.2 ⊚ φ.2) (Category.comp (Obj := C) φ.1 ψ.1) r))
       = Q.dimap ψ.1 ψ.2 (Q.dimap φ.1 φ.2 (t (P.dimap φ.2 φ.1 (P.dimap ψ.2 ψ.1 r))))
    rw [dimap_comp, dimap_comp]
-- #endregion

/-! ## Dinatural transformations do not compose -/

section
open Cats.I.L2_1 (Two up)

-- #region no-composite
/-- The identities, as a wedge over the hom-functor. -/
def identities (C : Type u) [Category.{u, 0} C] : DinatTrans (constProf C Unit) (homProf C) where
  app a _ := 𝟙 a
  dinatural {a b} f _ := by
    show f ⊚ 𝟙 a ⊚ 𝟙 a = 𝟙 b ⊚ 𝟙 b ⊚ f
    simp only [Category.comp_id, Category.id_comp]

/-- Red at Ash, blue at Birch. The hexagon starts at `Birch ⟶ Ash`, and there is no such arrow. -/
def mismatched : DinatTrans (homProf Two) trips where
  app | .lo => fun _ => ashRed | .hi => fun _ => birchBlue
  dinatural {a b} f r := match a, b, f, r with
    | .lo, .lo, _, _ => rfl
    | .hi, .hi, _, _ => rfl
    | .lo, .hi, _, r => (r : Two.hi ⟶ Two.lo).down.elim
    | .hi, .lo, f, _ => f.down.elim

/-- One after the other, they are not dinatural. -/
theorem no_composite : ¬ ∃ γ : DinatTrans (constProf Two Unit) trips,
    ∀ a s, γ.app a s = mismatched.app a ((identities Two).app a s) := by
  rintro ⟨γ, h⟩
  have hex : trips.rmap up (γ.app .lo ()) = trips.lmap up (γ.app .hi ()) := γ.dinatural up ()
  -- replace the two components of γ by the round trips that they are
  exact red_blue ((congrArg (trips.rmap up) (h .lo ())).symm.trans
    (hex.trans (congrArg (trips.lmap up) (h .hi ()))))
-- #endregion
end

end Cats.III.L6_2
