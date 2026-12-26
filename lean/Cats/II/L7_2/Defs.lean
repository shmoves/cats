/-
Lecture II 7.2: comonads categorically, comonoids, and the store comonad.
Definitions used by the chapter and the exercises.
`ComonadOn` is in `Cats/Algebra.lean`, `Adjunction` in `Cats/Adjunction.lean`,
monads in `Cats/I/L10_1`, monoid objects in `Cats/I/L10_2`, the currying adjunction in
`Cats/II/L6_1`, and the monad of an adjunction in `Cats/II/L6_2`.
-/
import Cats.Adjunction
import Cats.Algebra
import Cats.I.L10_1.Defs
import Cats.I.L10_2.Defs
import Cats.II.L2_1.Defs
import Cats.II.L5_2.Defs
import Cats.II.L6_1.Defs
import Cats.II.L6_2.Defs
namespace Cats.II.L7_2
open Cats
open Cats.I.L7_2 (Tensor)
open Cats.I.L10_1 (MonadOn State)
open Cats.I.L10_2 (cross alpha lam rho endo)
open Cats.II.L2_1 (opF)
open Cats.II.L5_2 (eta eta_natural triangle_L triangle_R)
open Cats.II.L6_1 (times power curryAdjunction)
open Cats.II.L6_2 (monadOf)

universe u v u₁ v₁ u₂ v₂

/-! ## The components of a comonad, with their types written out -/

section
variable {C : Type u} [Category.{u, v} C] {W : Functor C C}

-- #region components
/-- `ε_A : W A ⟶ A` and `δ_A : W A ⟶ W (W A)`. -/
def eps (w : ComonadOn W) (A : C) : W.obj A ⟶ A := w.extract.app A
def del (w : ComonadOn W) (A : C) : W.obj A ⟶ W.obj (W.obj A) := w.duplicate.app A

theorem eps_nat (w : ComonadOn W) {A B : C} (f : A ⟶ B) :
    f ⊚ eps w A = eps w B ⊚ W.map f := w.extract.naturality f
theorem del_nat (w : ComonadOn W) {A B : C} (f : A ⟶ B) :
    W.map (W.map f) ⊚ del w A = del w B ⊚ W.map f := w.duplicate.naturality f
theorem eps_del (w : ComonadOn W) (A : C) :
    eps w (W.obj A) ⊚ del w A = 𝟙 (W.obj A) := w.counit_left A
theorem map_eps_del (w : ComonadOn W) (A : C) :
    W.map (eps w A) ⊚ del w A = 𝟙 (W.obj A) := w.counit_right A
theorem del_del (w : ComonadOn W) (A : C) :
    del w (W.obj A) ⊚ del w A = W.map (del w A) ⊚ del w A := w.coassoc A
-- #endregion

-- #region extend
/-- `extend` in any category: first `δ`, then `f` inside every layer. -/
def extend (w : ComonadOn W) {A B : C} (f : W.obj A ⟶ B) : W.obj A ⟶ W.obj B :=
  W.map f ⊚ del w A

/-- Composition of co-Kleisli arrows, "g after f". -/
def coAfter (w : ComonadOn W) {A B X : C} (g : W.obj B ⟶ X) (f : W.obj A ⟶ B) : W.obj A ⟶ X :=
  g ⊚ extend w f
-- #endregion
end

/-! ## Running example: lists with at least one entry -/

-- #region ne
/-- A list with at least one entry. -/
inductive NE (A : Type) where
  | one  : A → NE A
  | more : A → NE A → NE A
deriving BEq, Repr

namespace NE
variable {A B : Type}

def map (f : A → B) : NE A → NE B
  | one a      => one (f a)
  | more a as  => more (f a) (map f as)

/-- `ε`: the first entry. There always is one. -/
def head : NE A → A
  | one a    => a
  | more a _ => a

/-- `δ`: the list from every position on. `[1, 2, 3]` becomes `[[1, 2, 3], [2, 3], [3]]`. -/
def tails : NE A → NE (NE A)
  | one a     => one (one a)
  | more a as => more (more a as) (tails as)
end NE
-- #endregion

-- #region ne-tests
def oneTwoThree : NE Nat := .more 1 (.more 2 (.one 3))

#guard oneTwoThree.head == 1
#guard oneTwoThree.tails == .more (.more 1 (.more 2 (.one 3))) (.more (.more 2 (.one 3)) (.one (.one 3)))
-- #endregion

namespace NE
variable {A B : Type}

theorem map_tails (f : A → B) (xs : NE A) : map (map f) (tails xs) = tails (map f xs) := by
  induction xs with
  | one a => rfl
  | more a as ih => show more _ _ = more _ _; rw [ih]; rfl

theorem head_tails (xs : NE A) : head (tails xs) = xs := by cases xs <;> rfl

theorem map_head_tails (xs : NE A) : map head (tails xs) = xs := by
  induction xs with
  | one a => rfl
  | more a as ih => show more a _ = more a as; rw [ih]

theorem tails_tails (xs : NE A) : tails (tails xs) = map tails (tails xs) := by
  induction xs with
  | one a => rfl
  | more a as ih => show more _ _ = more _ _; rw [ih]; rfl
end NE

-- #region ne-comonad
def neF : Functor Type Type where
  obj := NE
  map := NE.map
  map_id A := by funext xs; induction xs with
    | one a => rfl
    | more a as ih => exact congrArg (NE.more a) ih
  map_comp g f := by funext xs; induction xs with
    | one a => rfl
    | more a as ih => exact congrArg (NE.more (g (f a))) ih

def neComonad : ComonadOn neF where
  extract   := { app := fun _ => NE.head,  naturality := fun f => funext fun xs => by cases xs <;> rfl }
  duplicate := { app := fun _ => NE.tails, naturality := fun f => funext (NE.map_tails f) }
  counit_left  _ := funext NE.head_tails          -- [1,2,3] ↦ [[1,2,3],[2,3],[3]] ↦ [1,2,3]
  counit_right _ := funext NE.map_head_tails      -- [1,2,3] ↦ [[1,2,3],[2,3],[3]] ↦ [1, 2, 3]
  coassoc      _ := funext NE.tails_tails
-- #endregion

/-! ## A comonad on C is a monad on the opposite category -/

section
variable {C : Type u} [Category.{u, v} C]

-- #region op-monad
variable {W : Functor C C}

/-- A comonad on `C` gives a monad on `Op C`. Nothing is computed: every field is handed over. -/
def toOp (w : ComonadOn W) : MonadOn (opF W) where
  η := { app := fun A => w.extract.app A.unop
         naturality := fun f => (w.extract.naturality f).symm }     -- the square, read from the other end
  μ := { app := fun A => w.duplicate.app A.unop
         naturality := fun f => (w.duplicate.naturality f).symm }
  left_unit  A := w.counit_left A.unop
  right_unit A := w.counit_right A.unop
  assoc      A := w.coassoc A.unop

/-- And a monad on `Op C`, of this form, gives a comonad on `C`. -/
def ofOp (m : MonadOn (opF W)) : ComonadOn W where
  extract   := { app := fun A => m.η.app ⟨A⟩
                 naturality := fun {A B} f => (m.η.naturality (A := ⟨B⟩) (B := ⟨A⟩) f).symm }
  duplicate := { app := fun A => m.μ.app ⟨A⟩
                 naturality := fun {A B} f => (m.μ.naturality (A := ⟨B⟩) (B := ⟨A⟩) f).symm }
  counit_left  A := m.left_unit ⟨A⟩
  counit_right A := m.right_unit ⟨A⟩
  coassoc      A := m.assoc ⟨A⟩

theorem ofOp_toOp (w : ComonadOn W) : ofOp (toOp w) = w := rfl
theorem toOp_ofOp (m : MonadOn (opF W)) : toOp (ofOp m) = m := rfl
-- #endregion
end

/-! ## Comonoids -/

-- #region set-comonoid
/-- A comonoid on a type, with pairs as tensor. `lam`, `rho` and `alpha` are those of Lecture I 10.2. -/
structure SetComonoid (M : Type) where
  δ : M → M × M
  ε : M → Unit
  left    : lam ∘ cross ε id ∘ δ = id
  right   : rho ∘ cross id ε ∘ δ = id
  coassoc : alpha ∘ cross δ id ∘ δ = cross id δ ∘ δ
-- #endregion

-- #region copy
/-- Every type is a comonoid: copy and throw away. -/
def copy (M : Type) : SetComonoid M where
  δ x := (x, x)
  ε _ := ()
  left := rfl
  right := rfl
  coassoc := rfl
-- #endregion

-- #region only-copy
/-- And in no other way. The laws `left` and `right` each fix one half of the pair. -/
theorem only_copy {M : Type} (m : SetComonoid M) : m = copy M := by
  have second (x : M) : (m.δ x).2 = x := congrFun m.left x
  have first  (x : M) : (m.δ x).1 = x := congrFun m.right x
  have same : m.δ = (copy M).δ := funext fun x => Prod.ext (first x) (second x)
  cases m; cases same; rfl
-- #endregion

section
variable {C : Type u} [Category.{u, v} C]

-- #region comonoid-object
/-- A comonoid in a monoidal category. Compare `MonoidObj` in Lecture I 10.2. -/
structure ComonoidObj (V : Tensor C) (M : C) where
  δ : M ⟶ V.ob M M
  ε : M ⟶ V.unit
  left    : (V.left M).to ⊚ V.ar ε (𝟙 M) ⊚ δ = 𝟙 M
  right   : (V.right M).to ⊚ V.ar (𝟙 M) ε ⊚ δ = 𝟙 M
  coassoc : (V.assoc M M M).to ⊚ V.ar δ (𝟙 M) ⊚ δ = V.ar (𝟙 M) δ ⊚ δ
-- #endregion

/-- With pairs of types, `ComonoidObj` is `SetComonoid`. -/
def SetComonoid.toObj {M : Type} (m : SetComonoid M) : ComonoidObj Cats.I.L7_2.times M :=
  ⟨m.δ, m.ε, m.left, m.right, m.coassoc⟩

-- #region the-sentence
variable {W : Functor C C}

/-- What the two sides of the comonoid laws are at an object `A`, for composition as tensor. -/
theorem left_at (ε : NatTrans W (Functor.id C)) (δ : NatTrans W (W.comp W)) (A : C) :
    (((endo C).left W).to ⊚ (endo C).ar (Y := W) ε (𝟙 W) ⊚ δ : W ⟶ W).app A
      = (ε.app (W.obj A) : W.obj (W.obj A) ⟶ W.obj A) ⊚ δ.app A := by
  show 𝟙 _ ⊚ (ε.app (W.obj A) ⊚ W.map (𝟙 (W.obj A))) ⊚ δ.app A = _
  rw [Category.id_comp, W.map_id]
  exact congrArg (· ⊚ δ.app A) (Category.comp_id (ε.app (W.obj A)))

theorem right_at (ε : NatTrans W (Functor.id C)) (δ : NatTrans W (W.comp W)) (A : C) :
    (((endo C).right W).to ⊚ (endo C).ar (X := W) (𝟙 W) ε ⊚ δ : W ⟶ W).app A
      = W.map (ε.app A) ⊚ δ.app A := by
  show 𝟙 _ ⊚ (𝟙 _ ⊚ W.map (ε.app A)) ⊚ δ.app A = _
  rw [Category.id_comp]
  exact congrArg (· ⊚ δ.app A) (Category.id_comp (W.map (ε.app A)))

theorem coassoc_l (δ : NatTrans W (W.comp W)) (A : C) :
    (((endo C).assoc W W W).to ⊚ (endo C).ar δ (𝟙 W) ⊚ δ : W ⟶ W.comp (W.comp W)).app A
      = (δ.app (W.obj A) : W.obj (W.obj A) ⟶ W.obj (W.obj (W.obj A))) ⊚ δ.app A := by
  show 𝟙 _ ⊚ (δ.app (W.obj A) ⊚ W.map (𝟙 (W.obj A))) ⊚ δ.app A = _
  rw [Category.id_comp, W.map_id]
  exact congrArg (· ⊚ δ.app A) (Category.comp_id (δ.app (W.obj A)))

theorem coassoc_r (δ : NatTrans W (W.comp W)) (A : C) :
    ((endo C).ar (𝟙 W) δ ⊚ δ : W ⟶ W.comp (W.comp W)).app A = W.map (δ.app A) ⊚ δ.app A := by
  show (𝟙 _ ⊚ W.map (δ.app A)) ⊚ δ.app A = _
  exact congrArg (· ⊚ δ.app A) (Category.id_comp (W.map (δ.app A)))
-- #endregion

-- #region comonad-comonoid
/-- Equal natural transformations have equal components. -/
theorem at_ {F G : Functor C C} {α β : NatTrans F G} (h : α = β) (A : C) : α.app A = β.app A := by rw [h]

/-- A comonad is a comonoid in the category of endofunctors, with composition as tensor … -/
def toComonoid (w : ComonadOn W) : ComonoidObj (endo C) W where
  δ := w.duplicate
  ε := w.extract
  left    := NatTrans.ext fun A => (left_at w.extract w.duplicate A).trans (w.counit_left A)
  right   := NatTrans.ext fun A => (right_at w.extract w.duplicate A).trans (w.counit_right A)
  coassoc := NatTrans.ext fun A => (coassoc_l _ A).trans ((w.coassoc A).trans (coassoc_r _ A).symm)

/-- … and such a comonoid is a comonad. -/
def ofComonoid (m : ComonoidObj (endo C) W) : ComonadOn W where
  extract   := m.ε
  duplicate := m.δ
  counit_left  A := (left_at m.ε m.δ A).symm.trans (at_ m.left A)
  counit_right A := (right_at m.ε m.δ A).symm.trans (at_ m.right A)
  coassoc      A := (coassoc_l _ A).symm.trans ((at_ m.coassoc A).trans (coassoc_r _ A))
-- #endregion

theorem sentence_round_trip (w : ComonadOn W) : ofComonoid (toComonoid w) = w := rfl
theorem sentence_round_trip' (m : ComonoidObj (endo C) W) : toComonoid (ofComonoid m) = m := rfl
end

/-! ## The comonad of an adjunction -/

section
variable {C : Type u₁} [Category.{u₁, v₁} C] {D : Type u₂} [Category.{u₂, v₂} D]
  {L : Functor D C} {R : Functor C D}

-- #region comonad-of
/-- Every adjunction `L ⊣ R` gives a comonad on the source of `R`. Its functor is `L` after `R`. -/
def comonadOf (adj : Adjunction L R) : ComonadOn (L.comp R) where
  extract := adj.counit                                       -- ε is there already
  duplicate :=                                                -- δ = L η R
    { app := fun c => L.map (eta adj (R.obj c))
      naturality := fun {c c'} h =>
        calc L.map (R.map (L.map (R.map h))) ⊚ L.map (eta adj (R.obj c))
          _ = L.map (R.map (L.map (R.map h)) ⊚ eta adj (R.obj c)) := (L.map_comp _ _).symm
          _ = L.map (eta adj (R.obj c') ⊚ R.map h) := by rw [eta_natural]
          _ = L.map (eta adj (R.obj c')) ⊚ L.map (R.map h) := L.map_comp _ _ }
  counit_left c := triangle_L adj (R.obj c)                   -- the first triangle, at R c
  counit_right c :=                                           -- the second triangle, under L
    calc L.map (R.map (L5_2.eps adj c)) ⊚ L.map (eta adj (R.obj c))
      _ = L.map (R.map (L5_2.eps adj c) ⊚ eta adj (R.obj c)) := (L.map_comp _ _).symm
      _ = L.map (𝟙 (R.obj c)) := by rw [triangle_R]
      _ = 𝟙 (L.obj (R.obj c)) := L.map_id _
  coassoc c :=                                                -- naturality of η, at an arrow that is itself η
    let n := eta adj (R.obj c)
    calc L.map (eta adj (R.obj (L.obj (R.obj c)))) ⊚ L.map n
      _ = L.map (eta adj (R.obj (L.obj (R.obj c))) ⊚ n) := (L.map_comp _ _).symm
      _ = L.map (R.map (L.map n) ⊚ n) := congrArg (fun k => L.map k) (eta_natural adj n).symm
      _ = L.map (R.map (L.map n)) ⊚ L.map n := L.map_comp _ _
-- #endregion

-- #region op-adjunction
/-- Turn everything round: the functors keep their direction, and they exchange their roles.
The counit has become the unit, and the unit the counit. -/
def opAdj (adj : Adjunction L R) : Adjunction (opF R) (opF L) where
  unit   := { app := fun c => adj.counit.app c.unop
              naturality := fun f => (adj.counit.naturality f).symm }
  counit := { app := fun d => adj.unit.app d.unop
              naturality := fun f => (adj.unit.naturality f).symm }
  triangle_left  c := adj.triangle_right c.unop
  triangle_right d := adj.triangle_left d.unop
-- #endregion
end

/-! ## Store and state, from one adjunction -/

-- #region store
/-- A table and a position in it. -/
def Store (S A : Type) : Type := (S → A) × S

namespace Store
variable {S A B : Type}

def map (f : A → B) : Store S A → Store S B := fun (u, s) => (fun t => f (u t), s)

/-- Read the entry at the position. -/
def extract : Store S A → A := fun (u, s) => u s

/-- A table of stores: at place `t` stands the same table with the position moved to `t`. -/
def duplicate : Store S A → Store S (Store S A) := fun (u, s) => (fun t => (u, t), s)

/-- Use the rule `f` at every place of the old table. The position stays. -/
def extend (f : Store S A → B) : Store S A → Store S B := fun (u, s) => (fun t => f (u, t), s)
end Store
-- #endregion

-- #region store-comonad
def storeComonad (S : Type) : ComonadOn ((times S).comp (power S)) := comonadOf (curryAdjunction S)

variable (S A B : Type)
example : ((times S).comp (power S)).obj A = Store S A := rfl
example : (storeComonad S).extract.app A = @Store.extract S A := rfl
example : (storeComonad S).duplicate.app A = @Store.duplicate S A := rfl
example (f : A → B) : ((times S).comp (power S)).map f = @Store.map S A B f := rfl
example (f : Store S A → B) : L7_2.extend (storeComonad S) (B := B) f = Store.extend f := rfl
-- #endregion

-- #region state-too
/-- The other round trip is `State S` of Lecture I 10.1, as Lecture 6.2 found. -/
example : ((power S).comp (times S)).obj A = State S A := rfl
example : (monadOf (curryAdjunction S)).η.app A = @State.ret S A := rfl
example : (monadOf (curryAdjunction S)).μ.app A = @State.join S A := rfl
-- #endregion

-- #region weather
inductive Day | mon | tue | wed
deriving BEq, Repr

def temps : Day → Nat
  | .mon => 12
  | .tue => 15
  | .wed => 9

def today : Store Day Nat := (temps, .tue)

#guard today.extract == 15
#guard today.duplicate.extract.extract == 15
#guard (today.duplicate.1 .wed).extract == 9      -- the entry of the big table at Wednesday
-- #endregion

/-! ## Rules that look at the neighbourhood -/

-- #region pos-peek
/-- Where is the position? -/
def pos {S A : Type} : Store S A → S := fun (_, s) => s
/-- Read another entry, without moving. -/
def peek {S A : Type} (t : S) : Store S A → A := fun (u, _) => u t
-- #endregion

-- #region below-top
/-- How far below the warmest day is this day? It needs the entry *and* the whole table. -/
def belowTop (w : Store Day Nat) : Nat :=
  max (peek .mon w) (max (peek .tue w) (peek .wed w)) - w.extract

#guard belowTop today == 0
#guard (Store.extend belowTop today).1 .mon == 3
#guard (Store.extend belowTop today).1 .wed == 6
-- #endregion

-- #region network
/-- Five towns and the roads between them. The places have no order and no arithmetic. -/
inductive Town | a | b | c | d | e
deriving BEq, Repr

def roads : Town → List Town
  | .a => [.b]
  | .b => [.a, .c, .d]
  | .c => [.b, .d]
  | .d => [.b, .c, .e]
  | .e => [.d]

/-- The town knows the news if it did before, or if a neighbour did. -/
def heard (w : Store Town Bool) : Bool := w.extract || (roads (pos w)).any fun t => peek t w

def start : Store Town Bool := (fun t => t == .a, .a)
def who (w : Store Town Bool) : List Town := [Town.a, .b, .c, .d, .e].filter w.1

#guard who start == [.a]
#guard who (Store.extend heard start) == [.a, .b]
#guard who (Store.extend heard (Store.extend heard start)) == [.a, .b, .c, .d]
-- #endregion

-- #region board
/-- A cell of a board with 5 rows and 5 columns. Beyond the edge there is nothing. -/
abbrev Cell := Fin 5 × Fin 5

def cells : List Cell := (List.finRange 5).flatMap fun r => (List.finRange 5).map fun c => (r, c)

/-- The cells that touch `p`, also at a corner. Eight in the middle, three in a corner of the board. -/
def touching (p : Cell) : List Cell :=
  cells.filter fun q => q != p && q.1.val ≤ p.1.val + 1 && p.1.val ≤ q.1.val + 1
                             && q.2.val ≤ p.2.val + 1 && p.2.val ≤ q.2.val + 1

/-- The board as text. -/
def picture (u : Cell → Bool) : List String :=
  (List.finRange 5).map fun r =>
    String.ofList ((List.finRange 5).map fun c => if u (r, c) then '#' else '.')

/-- Three living cells next to each other, in the row `r`. -/
def three (r : Fin 5) : Cell → Bool := fun p => p.1 == r && 1 ≤ p.2.val && p.2.val ≤ 3

#guard picture (three 2) == [".....", ".....", ".###.", ".....", "....."]
#guard picture (three 0) == [".###.", ".....", ".....", ".....", "....."]
-- #endregion

/-! ## For the exercises -/

-- #region down
/-- An order as a category (Lecture I 10.1): `Up` has the natural numbers as objects. -/
abbrev Num := Cats.I.L10_1.Up

/-- Round down to a multiple of 3. -/
def down3 : Functor Num Num where
  obj n := ⟨3 * (n.val / 3)⟩
  map f := ⟨by have := f.down; show 3 * (_ / 3) ≤ 3 * (_ / 3); omega⟩
  map_id _ := rfl
  map_comp _ _ := rfl
-- #endregion

-- #region stream
/-- A stream as a function from its positions. `ε` reads place 0, and `δ` shifts. -/
def streamF : Functor Type Type := power Nat

def streamComonad : ComonadOn streamF where
  extract   := { app := fun _ => fun u => u 0, naturality := fun _ => rfl }
  duplicate := { app := fun _ => fun u n m => u (n + m), naturality := fun _ => rfl }
  counit_left _ := by funext u m; exact congrArg u (Nat.zero_add m)
  counit_right _ := rfl
  coassoc _ := by funext u k n m; exact congrArg u (Nat.add_assoc k n m)

/-- The rest of the table, from the position on. -/
def fromHere {A : Type} : Store Nat A → (Nat → A) := fun (u, s) => fun n => u (s + n)
-- #endregion

end Cats.II.L7_2
