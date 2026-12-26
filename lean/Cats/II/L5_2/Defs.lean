/-
Lecture II 5.2: Adjunctions. Definitions used by the exercises.
-/
import Cats.Adjunction
import Cats.I.L2_1.Defs
namespace Cats.II.L5_2
open Cats

universe u₁ v₁ u₂ v₂

/-! ## Rolls and coins -/

-- #region shop
/-- Rolls come in packs of 4, and a pack costs 3 coins. -/
def cost (d : Nat) : Nat := 3 * ((d + 3) / 4)    -- coins needed for `d` rolls
def rolls (c : Nat) : Nat := 4 * (c / 3)         -- most rolls for `c` coins

/-- "`c` coins are enough for `d` rolls", said with coins and said with rolls. -/
theorem shop (d c : Nat) : cost d ≤ c ↔ d ≤ rolls c := by
  unfold cost rolls
  omega
-- #endregion

-- #region halves
/-- Doubling stands on the right in the first line, and on the left in the second. -/
theorem halfUp_double (d c : Nat) : (d + 1) / 2 ≤ c ↔ d ≤ 2 * c := by omega
theorem double_halfDown (d c : Nat) : 2 * d ≤ c ↔ d ≤ c / 2 := by omega
-- #endregion

-- #region nat-le
/-- The natural numbers as a category: an arrow `a ⟶ b` is a proof of `a ≤ b`. -/
structure NatLe where
  n : Nat

instance : Category NatLe where
  Hom a b := PLift (a.n ≤ b.n)
  id a := ⟨Nat.le_refl a.n⟩
  comp g f := ⟨Nat.le_trans f.down g.down⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- A monotone function is a functor (Lecture I 6.1). -/
def monotoneF (f : Nat → Nat) (mono : ∀ a b, a ≤ b → f a ≤ f b) : Functor NatLe NatLe where
  obj a := ⟨f a.n⟩
  map h := ⟨mono _ _ h.down⟩
  map_id _ := rfl
  map_comp _ _ := rfl
-- #endregion

-- #region shop-adjunction
def costF : Functor NatLe NatLe := monotoneF cost (by unfold cost; omega)
def rollsF : Functor NatLe NatLe := monotoneF rolls (by unfold rolls; omega)

def shopAdj : Adjunction costF rollsF where
  unit   := { app := fun d => ⟨(shop d.n (cost d.n)).mp (Nat.le_refl _)⟩, naturality := fun _ => rfl }
  counit := { app := fun c => ⟨(shop (rolls c.n) c.n).mpr (Nat.le_refl _)⟩, naturality := fun _ => rfl }
  triangle_left _ := rfl     -- two arrows with the same ends in an order are equal
  triangle_right _ := rfl
-- #endregion

/-! ## Types with a default value -/

-- #region pointed
/-- A type together with one chosen value, its default. -/
structure Pointed where
  carrier : Type
  pt : carrier

/-- An arrow is a function that sends the default to the default. -/
structure Pointed.Hom (X Y : Pointed) where
  fn : X.carrier → Y.carrier
  keeps : fn X.pt = Y.pt

theorem Pointed.Hom.ext {X Y : Pointed} {f g : Pointed.Hom X Y} (h : ∀ x, f.fn x = g.fn x) :
    f = g := by
  cases f; cases g
  congr
  funext x
  exact h x

instance : Category Pointed where
  Hom := Pointed.Hom
  id _ := ⟨fun x => x, rfl⟩
  comp g f := ⟨fun x => g.fn (f.fn x), by rw [f.keeps, g.keeps]⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl
-- #endregion

-- #region pointed-functors
/-- `L`: add a new value `none`, and make it the default. -/
def addDefault : Functor Type Pointed where
  obj A := ⟨Option A, none⟩
  map f := ⟨Option.map f, rfl⟩
  map_id _ := Pointed.Hom.ext fun m => by cases m <;> rfl
  map_comp _ _ := Pointed.Hom.ext fun m => by cases m <;> rfl

/-- `R`: keep the type, and forget which value was the default. -/
def dropDefault : Functor Pointed Type where
  obj X := X.carrier
  map f := f.fn
  map_id _ := rfl
  map_comp _ _ := rfl
-- #endregion

-- #region option-adjunction
def optionAdj : Adjunction addDefault dropDefault where
  unit := {
    app := fun _ x => some x                             -- wrap
    naturality := fun _ => rfl }
  counit := {
    app := fun X => ⟨fun m => m.getD X.pt, rfl⟩          -- unwrap; for `none` take the default
    naturality := fun f => Pointed.Hom.ext fun m => by
      cases m with
      | none => exact f.keeps
      | some _ => rfl }
  triangle_left _ := Pointed.Hom.ext fun m => by cases m <;> rfl
  triangle_right _ := rfl
-- #endregion

/-! ## The version with hom-sets -/

variable {C : Type u₁} [Category.{u₁, v₁} C] {D : Type u₂} [Category.{u₂, v₂} D]

-- #region hom-adjunction
/-- For all `d` and `c`: arrows `L d ⟶ c` correspond to arrows `d ⟶ R c`, naturally in both. -/
structure HomAdjunction (L : Functor D C) (R : Functor C D) where
  φ : {d : D} → {c : C} → (L.obj d ⟶ c) → (d ⟶ R.obj c)
  ψ : {d : D} → {c : C} → (d ⟶ R.obj c) → (L.obj d ⟶ c)
  ψ_φ : ∀ {d : D} {c : C} (f : L.obj d ⟶ c), ψ (φ f) = f
  φ_ψ : ∀ {d : D} {c : C} (g : d ⟶ R.obj c), φ (ψ g) = g
  target : ∀ {d : D} {c c' : C} (h : c ⟶ c') (f : L.obj d ⟶ c), φ (h ⊚ f) = R.map h ⊚ φ f
  source : ∀ {d d' : D} {c : C} (f : L.obj d ⟶ c) (k : d' ⟶ d), φ (f ⊚ L.map k) = φ f ⊚ k
-- #endregion

variable {L : Functor D C} {R : Functor C D}

-- #region unit-natural
/-- The naturality square of the unit, from the two squares of `φ`. -/
theorem HomAdjunction.unit_natural (H : HomAdjunction L R) {d d' : D} (k : d ⟶ d') :
    R.map (L.map k) ⊚ H.φ (𝟙 (L.obj d)) = H.φ (𝟙 (L.obj d')) ⊚ k :=
  calc R.map (L.map k) ⊚ H.φ (𝟙 (L.obj d))
      = H.φ (L.map k ⊚ 𝟙 (L.obj d))       := (H.target _ _).symm
    _ = H.φ (𝟙 (L.obj d') ⊚ L.map k)      := by rw [Category.comp_id, Category.id_comp]
    _ = H.φ (𝟙 (L.obj d')) ⊚ k            := H.source _ _
-- #endregion

/-- `ψ` is natural too, because it undoes `φ`. -/
theorem HomAdjunction.ψ_target (H : HomAdjunction L R) {d : D} {c c' : C} (h : c ⟶ c')
    (g : d ⟶ R.obj c) : H.ψ (R.map h ⊚ g) = h ⊚ H.ψ g := by
  rw [← H.ψ_φ (h ⊚ H.ψ g), H.target, H.φ_ψ]

theorem HomAdjunction.ψ_source (H : HomAdjunction L R) {d d' : D} {c : C} (g : d ⟶ R.obj c)
    (k : d' ⟶ d) : H.ψ (g ⊚ k) = H.ψ g ⊚ L.map k := by
  rw [← H.ψ_φ (H.ψ g ⊚ L.map k), H.source, H.φ_ψ]

theorem HomAdjunction.counit_natural (H : HomAdjunction L R) {c c' : C} (h : c ⟶ c') :
    h ⊚ H.ψ (𝟙 (R.obj c)) = H.ψ (𝟙 (R.obj c')) ⊚ L.map (R.map h) := by
  rw [← H.ψ_target, ← H.ψ_source, Category.comp_id, Category.id_comp]

-- #region to-unit
/-- From hom-sets to unit and counit: translate the identities. -/
def HomAdjunction.toUnit (H : HomAdjunction L R) : Adjunction L R where
  unit   := { app := fun d => H.φ (𝟙 (L.obj d)), naturality := H.unit_natural }
  counit := { app := fun c => H.ψ (𝟙 (R.obj c)), naturality := H.counit_natural }
  triangle_left d :=
    calc H.ψ (𝟙 (R.obj (L.obj d))) ⊚ L.map (H.φ (𝟙 (L.obj d)))
        = H.ψ (𝟙 _ ⊚ H.φ (𝟙 (L.obj d)))   := (H.ψ_source _ _).symm
      _ = H.ψ (H.φ (𝟙 (L.obj d)))         := by rw [Category.id_comp]
      _ = 𝟙 (L.obj d)                     := H.ψ_φ _
  triangle_right c :=
    calc R.map (H.ψ (𝟙 (R.obj c))) ⊚ H.φ (𝟙 (L.obj (R.obj c)))
        = H.φ (H.ψ (𝟙 (R.obj c)) ⊚ 𝟙 _)   := (H.target _ _).symm
      _ = H.φ (H.ψ (𝟙 (R.obj c)))         := by rw [Category.comp_id]
      _ = 𝟙 (R.obj c)                     := H.φ_ψ _
-- #endregion

-- #region eta-eps
/-- The components of unit and counit, with their ends written out. -/
def eta (A : Adjunction L R) (d : D) : d ⟶ R.obj (L.obj d) := A.unit.app d
def eps (A : Adjunction L R) (c : C) : L.obj (R.obj c) ⟶ c := A.counit.app c
-- #endregion

theorem eta_natural (A : Adjunction L R) {d d' : D} (k : d ⟶ d') :
    R.map (L.map k) ⊚ eta A d = eta A d' ⊚ k := A.unit.naturality k

theorem eps_natural (A : Adjunction L R) {c c' : C} (h : c ⟶ c') :
    h ⊚ eps A c = eps A c' ⊚ L.map (R.map h) := A.counit.naturality h

theorem triangle_L (A : Adjunction L R) (d : D) :
    eps A (L.obj d) ⊚ L.map (eta A d) = 𝟙 (L.obj d) := A.triangle_left d

theorem triangle_R (A : Adjunction L R) (c : C) :
    R.map (eps A c) ⊚ eta A (R.obj c) = 𝟙 (R.obj c) := A.triangle_right c

-- #region translate
/-- `φ`, from `C` to `D`: apply `R`, and put the unit in front. -/
def toRight (A : Adjunction L R) {d : D} {c : C} (f : L.obj d ⟶ c) : d ⟶ R.obj c :=
  R.map f ⊚ eta A d

/-- `ψ`, from `D` to `C`: apply `L`, and put the counit behind. -/
def toLeft (A : Adjunction L R) {d : D} {c : C} (g : d ⟶ R.obj c) : L.obj d ⟶ c :=
  eps A c ⊚ L.map g
-- #endregion

-- #region there-and-back
/-- Translate `f` to the right and back: nothing has changed. -/
theorem toLeft_toRight (A : Adjunction L R) {d : D} {c : C} (f : L.obj d ⟶ c) :
    toLeft A (toRight A f) = f := by
  show eps A c ⊚ L.map (R.map f ⊚ eta A d) = f
  rw [L.map_comp]              -- L respects composition
  rw [← Category.assoc]
  rw [← eps_natural]           -- the counit is natural
  rw [Category.assoc]
  rw [triangle_L]              -- the left triangle
  rw [Category.comp_id]
-- #endregion

/-- And the other way: the mirror image, with the right triangle. -/
theorem toRight_toLeft (A : Adjunction L R) {d : D} {c : C} (g : d ⟶ R.obj c) :
    toRight A (toLeft A g) = g := by
  show R.map (eps A c ⊚ L.map g) ⊚ eta A d = g
  rw [R.map_comp, Category.assoc, eta_natural, ← Category.assoc, triangle_R, Category.id_comp]

-- #region to-hom
/-- Natural in the target: `h` after `f` becomes `R h` after the translation of `f`. -/
theorem toRight_after (A : Adjunction L R) {d : D} {c c' : C} (h : c ⟶ c') (f : L.obj d ⟶ c) :
    toRight A (h ⊚ f) = R.map h ⊚ toRight A f := by
  unfold toRight
  rw [R.map_comp, Category.assoc]

/-- Natural in the source: `L k` before `f` becomes `k` before the translation of `f`. -/
theorem toRight_before (A : Adjunction L R) {d d' : D} {c : C} (f : L.obj d ⟶ c) (k : d' ⟶ d) :
    toRight A (f ⊚ L.map k) = toRight A f ⊚ k := by
  unfold toRight
  rw [R.map_comp, Category.assoc, eta_natural, Category.assoc]

/-- From unit and counit to hom-sets. -/
def toHom (A : Adjunction L R) : HomAdjunction L R where
  φ := toRight A
  ψ := toLeft A
  ψ_φ := toLeft_toRight A
  φ_ψ := toRight_toLeft A
  target := toRight_after A
  source := toRight_before A
-- #endregion

theorem Adjunction.ext {A B : Adjunction L R} (hu : ∀ d, A.unit.app d = B.unit.app d)
    (hc : ∀ c, A.counit.app c = B.counit.app c) : A = B := by
  cases A; cases B
  congr
  · exact NatTrans.ext hu
  · exact NatTrans.ext hc

-- #region same-notion
/-- Going round changes nothing, whichever version you start with. -/
theorem unit_version_kept (A : Adjunction L R) : (toHom A).toUnit = A :=
  Adjunction.ext
    (fun d => show R.map (𝟙 (L.obj d)) ⊚ eta A d = eta A d by rw [R.map_id, Category.id_comp])
    (fun c => show eps A c ⊚ L.map (𝟙 (R.obj c)) = eps A c by rw [L.map_id, Category.comp_id])

theorem hom_version_kept (H : HomAdjunction L R) {d : D} {c : C} (f : L.obj d ⟶ c) :
    (toHom H.toUnit).φ f = H.φ f :=
  calc R.map f ⊚ H.φ (𝟙 (L.obj d))
      = H.φ (f ⊚ 𝟙 (L.obj d))  := (H.target f _).symm
    _ = H.φ f                  := by rw [Category.comp_id]
-- #endregion

/-! ## Hom-sets of the same size are not enough -/

-- #region button
/-- One object; the arrows are `false` (do nothing) and `true` (press), and pressing twice does nothing. -/
inductive Button where
  | it

instance : Category Button where
  Hom _ _ := Bool
  id _ := false
  comp g f := g ^^ f
  id_comp f := by cases f <;> rfl
  comp_id f := by cases f <;> rfl
  assoc h g f := by cases h <;> cases g <;> cases f <;> rfl

/-- The functor that ignores the button: every arrow goes to the identity. -/
def ignore : Functor Button Button where
  obj _ := .it
  map _ := false
  map_id _ := rfl
  map_comp _ _ := rfl
-- #endregion

/-! ## Uniqueness -/

-- #region compare
/-- Two right adjoints of the same `L`. Translate the identity to the left with one adjunction
and back to the right with the other. -/
def compare {R' : Functor C D} (H : HomAdjunction L R) (H' : HomAdjunction L R') (c : C) :
    R.obj c ⟶ R'.obj c :=
  H'.φ (H.ψ (𝟙 (R.obj c)))

/-- Composing with `compare` is the same as translating left and right. -/
theorem compare_after {R' : Functor C D} (H : HomAdjunction L R) (H' : HomAdjunction L R')
    {d : D} {c : C} (g : d ⟶ R.obj c) : compare H H' c ⊚ g = H'.φ (H.ψ g) := by
  unfold compare
  rw [← H'.source, ← H.ψ_source, Category.id_comp]

/-- There and back is the identity. Exchange the roles for the other equation. -/
theorem compare_inverse {R' : Functor C D} (H : HomAdjunction L R) (H' : HomAdjunction L R')
    (c : C) : compare H' H c ⊚ compare H H' c = 𝟙 (R.obj c) := by
  rw [compare_after]                 -- H.φ (H'.ψ (compare H H' c))
  unfold compare
  rw [H'.ψ_φ, H.φ_ψ]
-- #endregion

/-- The comparison is natural. -/
theorem compare_natural {R' : Functor C D} (H : HomAdjunction L R) (H' : HomAdjunction L R')
    {c c' : C} (h : c ⟶ c') : R'.map h ⊚ compare H H' c = compare H H' c' ⊚ R.map h := by
  rw [compare_after]
  unfold compare
  rw [← H'.target, ← H.ψ_target, Category.comp_id]

/-! ## An equivalence gives an adjunction -/

-- #region equivalence
/-- Two functors whose round trips are naturally isomorphic to the identity. The triangle
identities are not demanded. -/
structure CatEquiv (L : Functor D C) (R : Functor C D) where
  η  : ∀ d : D, d ⟶ R.obj (L.obj d)
  η' : ∀ d : D, R.obj (L.obj d) ⟶ d
  η'_η  : ∀ d, η' d ⊚ η d = 𝟙 d
  η_η'  : ∀ d, η d ⊚ η' d = 𝟙 (R.obj (L.obj d))
  η_nat : ∀ {d d' : D} (k : d ⟶ d'), R.map (L.map k) ⊚ η d = η d' ⊚ k
  ε  : ∀ c : C, L.obj (R.obj c) ⟶ c
  ε' : ∀ c : C, c ⟶ L.obj (R.obj c)
  ε'_ε  : ∀ c, ε' c ⊚ ε c = 𝟙 (L.obj (R.obj c))
  ε_ε'  : ∀ c, ε c ⊚ ε' c = 𝟙 c
  ε_nat : ∀ {c c' : C} (h : c ⟶ c'), h ⊚ ε c = ε c' ⊚ L.map (R.map h)
-- #endregion

theorem CatEquiv.L_faithful (E : CatEquiv L R) {d d' : D} {k k' : d ⟶ d'}
    (h : L.map k = L.map k') : k = k' := by
  have get (j : d ⟶ d') : E.η' d' ⊚ (R.map (L.map j) ⊚ E.η d) = j := by
    rw [E.η_nat, ← Category.assoc, E.η'_η, Category.id_comp]
  rw [← get k, h, get k']

theorem CatEquiv.R_faithful (E : CatEquiv L R) {c c' : C} {f f' : c ⟶ c'}
    (h : R.map f = R.map f') : f = f' := by
  have get (j : c ⟶ c') : (E.ε c' ⊚ L.map (R.map j)) ⊚ E.ε' c = j := by
    rw [← E.ε_nat, Category.assoc, E.ε_ε', Category.comp_id]
  rw [← get f, h, get f']

/-- `R` is full: every `g : R c ⟶ R c'` is `R` of an arrow, and here is one. -/
def CatEquiv.lift (E : CatEquiv L R) {c c' : C} (g : R.obj c ⟶ R.obj c') : c ⟶ c' :=
  E.ε c' ⊚ L.map g ⊚ E.ε' c

theorem CatEquiv.map_lift (E : CatEquiv L R) {c c' : C} (g : R.obj c ⟶ R.obj c') :
    R.map (E.lift g) = g := by
  have same : E.ε c' ⊚ L.map (R.map (E.lift g)) = E.ε c' ⊚ L.map g := by
    rw [← E.ε_nat]
    unfold CatEquiv.lift
    rw [Category.assoc, Category.assoc, E.ε'_ε, Category.comp_id]
  have cancel (j : L.obj (R.obj c) ⟶ L.obj (R.obj c')) : E.ε' c' ⊚ (E.ε c' ⊚ j) = j := by
    rw [← Category.assoc, E.ε'_ε, Category.id_comp]
  apply E.L_faithful
  rw [← cancel (L.map (R.map (E.lift g))), same, cancel]

-- #region equivalence-adjunction
/-- `f ↦ R f ⊚ η` is a natural bijection, because `R` is full and faithful and `η` can be undone. -/
def CatEquiv.toHomAdjunction (E : CatEquiv L R) : HomAdjunction L R where
  φ {d _} f := R.map f ⊚ E.η d
  ψ {d _} g := E.lift (g ⊚ E.η' d)        -- the arrow that `R` sends to `g ⊚ η' d`
  ψ_φ f := by
    apply E.R_faithful
    rw [E.map_lift, Category.assoc, E.η_η', Category.comp_id]
  φ_ψ g := by rw [E.map_lift, Category.assoc, E.η'_η, Category.comp_id]
  target h f := by rw [R.map_comp, Category.assoc]
  source f k := by rw [R.map_comp, Category.assoc, E.η_nat, Category.assoc]

/-- So every equivalence gives an adjunction, and its unit is the old `η`. -/
theorem CatEquiv.unit_kept (E : CatEquiv L R) (d : D) :
    E.toHomAdjunction.toUnit.unit.app d = E.η d :=
  show R.map (𝟙 (L.obj d)) ⊚ E.η d = E.η d by rw [R.map_id, Category.id_comp]
-- #endregion

/-! ## In programming: endofunctors of types -/

-- #region program-adjunction
/-- The interface of a pair of adjoint endofunctors of types, as a program sees it. -/
class AdjointTypes (L R : Type → Type) where
  mapL : {A B : Type} → (A → B) → L A → L B
  mapR : {A B : Type} → (A → B) → R A → R B
  unit   : {A : Type} → A → R (L A)
  counit : {B : Type} → L (R B) → B

/-- The two translations need nothing more. -/
def leftAdjunct {L R : Type → Type} [AdjointTypes L R] {A B : Type} (f : L A → B) : A → R B :=
  fun a => AdjointTypes.mapR L f (AdjointTypes.unit a)

def rightAdjunct {L R : Type → Type} [AdjointTypes L R] {A B : Type} (g : A → R B) : L A → B :=
  fun la => AdjointTypes.counit (AdjointTypes.mapL R g la)
-- #endregion

/-! ## For the exercises -/

-- #region galois
/-- Two functions between the natural numbers that answer one question from two sides. -/
def Galois (l r : Nat → Nat) : Prop := ∀ d c, l d ≤ c ↔ d ≤ r c
-- #endregion

-- #region truth
/-- Truth values as a category: an arrow `p ⟶ q` is a proof that `p` implies `q`. -/
structure Truth where
  holds : Prop

instance : Category Truth where
  Hom p q := PLift (p.holds → q.holds)
  id _ := ⟨fun h => h⟩
  comp g f := ⟨fun h => g.down (f.down h)⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- `L`: "does this type have a value?" -/
def inhabited : Functor Type Truth where
  obj A := ⟨Nonempty A⟩
  map f := ⟨fun ⟨a⟩ => ⟨f a⟩⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `R`: a type with one value if `p` holds, and with none if not. -/
def asType : Functor Truth Type where
  obj p := PLift p.holds
  map h := fun x => ⟨h.down x.down⟩
  map_id _ := rfl
  map_comp _ _ := rfl
-- #endregion

-- #region initial
/-- `i` has exactly one arrow to every object (Lecture I 4.1). -/
def IsInitial {E : Type u₁} [Category.{u₁, v₁} E] (i : E) : Prop :=
  ∀ x : E, ∃ f : i ⟶ x, ∀ g : i ⟶ x, g = f
-- #endregion

end Cats.II.L5_2
