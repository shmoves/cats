/-
Lecture II 6.2: Free/forgetful adjunctions, and the monad of an adjunction.
Definitions used by the chapter and the exercises.
-/
import Cats.Adjunction
import Cats.I.L2_1.Defs
import Cats.I.L10_1.Defs
namespace Cats.II.L6_2
open Cats Cats.I.L10_1

/-! ## Monoids, as in Lecture II 3.2 -/

-- #region mon
/-- A monoid, as in Lecture II 3.2: elements, an operation, a unit, and the laws. -/
structure Mon where
  Carrier : Type
  mul : Carrier → Carrier → Carrier
  one : Carrier
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)

/-- A homomorphism: a function on elements that respects unit and operation. -/
structure MonHom (M N : Mon) where
  toFun : M.Carrier → N.Carrier
  map_one : toFun M.one = N.one
  map_mul : ∀ a b, toFun (M.mul a b) = N.mul (toFun a) (toFun b)
-- #endregion

theorem MonHom.ext {M N : Mon} {g h : MonHom M N} (e : g.toFun = h.toFun) : g = h := by
  cases g; cases h; cases e; rfl

instance monCategory : Category Mon where
  Hom := MonHom
  id M := ⟨fun a => a, rfl, fun _ _ => rfl⟩
  comp g f :=
    { toFun := fun a => g.toFun (f.toFun a)
      map_one := by rw [f.map_one, g.map_one]
      map_mul := fun a b => by rw [f.map_mul, g.map_mul] }
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- Lists over `X` with `++`: the free monoid on `X`. -/
def lists (X : Type) : Mon :=
  ⟨List X, (· ++ ·), [], List.nil_append, List.append_nil, List.append_assoc⟩

def natAdd : Mon := ⟨Nat, (· + ·), 0, Nat.zero_add, Nat.add_zero, Nat.add_assoc⟩
def natMul : Mon := ⟨Nat, (· * ·), 1, Nat.one_mul, Nat.mul_one, Nat.mul_assoc⟩

/-! ## The two functors -/

-- #region functors
/-- The forgetful functor: down from monoids to types. -/
def U : Functor Mon Type where
  obj M := M.Carrier
  map h := h.toFun
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The free functor: up from types to monoids. On arrows it is `List.map`. -/
def F : Functor Type Mon where
  obj X := lists X
  map f := ⟨List.map f, rfl, fun _ _ => List.map_append⟩
  map_id _ := MonHom.ext (funext fun xs => List.map_id xs)
  map_comp g f := MonHom.ext (funext fun xs => (List.map_map (g := g) (f := f) (l := xs)).symm)
-- #endregion

/-! ## Unit and counit -/

-- #region evaluate
/-- Multiply out a list of elements of `M`. -/
def multiply (M : Mon) : List M.Carrier → M.Carrier
  | []      => M.one
  | m :: ms => M.mul m (multiply M ms)

theorem multiply_append (M : Mon) (xs ys : List M.Carrier) :
    multiply M (xs ++ ys) = M.mul (multiply M xs) (multiply M ys) := by
  induction xs with
  | nil => exact (M.one_mul _).symm
  | cons x xs ih =>
    show M.mul x (multiply M (xs ++ ys)) = _
    rw [ih]; exact (M.mul_assoc _ _ _).symm

/-- As an arrow of `Mon`, from the free monoid on *all* elements of `M` to `M`. -/
def evaluate (M : Mon) : F.obj (U.obj M) ⟶ M :=
  ⟨multiply M, rfl, multiply_append M⟩
-- #endregion

-- #region evaluate-tests
def numbers : List Nat := [2, 3, 4]
def words : List (List Char) := [['a', 'b'], [], ['c']]

example : multiply natAdd numbers = (9 : Nat)  := rfl     -- one list of elements, two monoids
example : multiply natMul numbers = (24 : Nat) := rfl
example : multiply (lists Char) words = ['a', 'b', 'c'] := rfl
-- #endregion

-- #region two-facts
/-- A homomorphism may be applied after multiplying out, or before. This is naturality of ε. -/
theorem hom_multiply {M N : Mon} (h : M ⟶ N) (ms : List M.Carrier) :
    h.toFun (multiply M ms) = multiply N (ms.map h.toFun) := by
  induction ms with
  | nil => exact h.map_one
  | cons m ms ih =>
    calc h.toFun (M.mul m (multiply M ms))
      _ = N.mul (h.toFun m) (h.toFun (multiply M ms))          := h.map_mul _ _
      _ = N.mul (h.toFun m) (multiply N (ms.map h.toFun)) := by rw [ih]

/-- Cut a list into one-entry lists and join them: nothing has changed. -/
theorem multiply_singles (X : Type) (xs : List X) :
    multiply (lists X) (xs.map fun x => [x]) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (x :: ·) ih
-- #endregion

-- #region adjunction
/-- Free is left adjoint to forgetful. -/
def freeForget : Adjunction F U where
  unit   := { app := fun _ x => [x],  naturality := fun _ => rfl }          -- wrap
  counit := { app := evaluate                                               -- evaluate
              naturality := fun h => MonHom.ext (funext (hom_multiply h)) }
  triangle_left  X := MonHom.ext (funext (multiply_singles X))   -- [1, 2] ↦ [[1], [2]] ↦ [1, 2]
  triangle_right M := funext M.mul_one                           -- m ↦ [m] ↦ m · e
-- #endregion

/-! ## The two directions between the hom-sets, for any adjunction -/

section
universe u₁ v₁ u₂ v₂
variable {C : Type u₁} [Category.{u₁, v₁} C] {D : Type u₂} [Category.{u₂, v₂} D]
  {L : Functor D C} {R : Functor C D}

-- #region transpose
/-- Down: from an arrow of `C` to an arrow of `D`. Apply `R`, then start with the unit. -/
def toRight (adj : Adjunction L R) {d : D} {c : C} (h : L.obj d ⟶ c) : d ⟶ R.obj c :=
  R.map h ⊚ adj.unit.app d

/-- Up: from an arrow of `D` to an arrow of `C`. Apply `L`, then end with the counit. -/
def toLeft (adj : Adjunction L R) {d : D} {c : C} (q : d ⟶ R.obj c) : L.obj d ⟶ c :=
  adj.counit.app c ⊚ L.map q
-- #endregion

-- #region components
/-- The unit and the counit with their types written out: `(R ∘ L) d` as `R (L d)`, and so on. -/
def wrap (adj : Adjunction L R) (d : D) : d ⟶ R.obj (L.obj d) := adj.unit.app d
def eval (adj : Adjunction L R) (c : C) : L.obj (R.obj c) ⟶ c := adj.counit.app c

theorem wrap_nat (adj : Adjunction L R) {d d' : D} (q : d ⟶ d') :
    R.map (L.map q) ⊚ wrap adj d = wrap adj d' ⊚ q := adj.unit.naturality q
theorem eval_nat (adj : Adjunction L R) {c c' : C} (h : c ⟶ c') :
    h ⊚ eval adj c = eval adj c' ⊚ L.map (R.map h) := adj.counit.naturality h
theorem eval_wrap (adj : Adjunction L R) (d : D) :
    eval adj (L.obj d) ⊚ L.map (wrap adj d) = 𝟙 (L.obj d) := adj.triangle_left d
theorem wrap_eval (adj : Adjunction L R) (c : C) :
    R.map (eval adj c) ⊚ wrap adj (R.obj c) = 𝟙 (R.obj c) := adj.triangle_right c
-- #endregion

-- #region round-trips
/-- Down and up again: the arrow of `C` we started with. -/
theorem up_down (adj : Adjunction L R) {d : D} {c : C} (h : L.obj d ⟶ c) :
    toLeft adj (toRight adj h) = h :=
  calc eval adj c ⊚ L.map (R.map h ⊚ wrap adj d)
    _ = eval adj c ⊚ (L.map (R.map h) ⊚ L.map (wrap adj d)) := by rw [L.map_comp]
    _ = (eval adj c ⊚ L.map (R.map h)) ⊚ L.map (wrap adj d) := (Category.assoc _ _ _).symm
    _ = (h ⊚ eval adj (L.obj d)) ⊚ L.map (wrap adj d)       := by rw [eval_nat]
    _ = h ⊚ (eval adj (L.obj d) ⊚ L.map (wrap adj d))       := Category.assoc _ _ _
    _ = h                                                   := by rw [eval_wrap, Category.comp_id]

/-- Up and down again: the arrow of `D` we started with. -/
theorem down_up (adj : Adjunction L R) {d : D} {c : C} (q : d ⟶ R.obj c) :
    toRight adj (toLeft adj q) = q :=
  calc R.map (eval adj c ⊚ L.map q) ⊚ wrap adj d
    _ = (R.map (eval adj c) ⊚ R.map (L.map q)) ⊚ wrap adj d := by rw [R.map_comp]
    _ = R.map (eval adj c) ⊚ (R.map (L.map q) ⊚ wrap adj d) := Category.assoc _ _ _
    _ = R.map (eval adj c) ⊚ (wrap adj (R.obj c) ⊚ q)       := by rw [wrap_nat]
    _ = (R.map (eval adj c) ⊚ wrap adj (R.obj c)) ⊚ q       := (Category.assoc _ _ _).symm
    _ = q                                                   := by rw [wrap_eval, Category.id_comp]
-- #endregion

/-! ## The monad of an adjunction -/

-- #region monad-of
/-- Every adjunction `L ⊣ R` gives a monad on the source of `L`. Its functor is `R` after `L`. -/
def monadOf (adj : Adjunction L R) : MonadOn (R.comp L) where
  η := adj.unit
  μ :=
    { app := fun d => R.map (eval adj (L.obj d))
      naturality := fun {d d'} q =>
        calc R.map (L.map q) ⊚ R.map (eval adj (L.obj d))
          _ = R.map (L.map q ⊚ eval adj (L.obj d)) := (R.map_comp _ _).symm
          _ = R.map (eval adj (L.obj d') ⊚ L.map (R.map (L.map q))) := by rw [eval_nat]
          _ = R.map (eval adj (L.obj d')) ⊚ R.map (L.map (R.map (L.map q))) := R.map_comp _ _ }
  left_unit d := wrap_eval adj (L.obj d)             -- the triangle identity of R, at L d
  right_unit d :=                                    -- the triangle identity of L, under R
    calc R.map (eval adj (L.obj d)) ⊚ R.map (L.map (wrap adj d))
      _ = R.map (eval adj (L.obj d) ⊚ L.map (wrap adj d)) := (R.map_comp _ _).symm
      _ = R.map (𝟙 (L.obj d)) := by rw [eval_wrap]
      _ = 𝟙 (R.obj (L.obj d)) := R.map_id _
  assoc d :=                                         -- naturality of ε, at an arrow that is itself ε
    let e := eval adj (L.obj d)
    calc R.map e ⊚ R.map (eval adj (L.obj (R.obj (L.obj d))))
      _ = R.map (e ⊚ eval adj (L.obj (R.obj (L.obj d)))) := (R.map_comp _ _).symm
      _ = R.map (e ⊚ L.map (R.map e)) := congrArg (fun k => R.map k) (eval_nat adj e)
      _ = R.map e ⊚ R.map (L.map (R.map e)) := R.map_comp _ _
-- #endregion

-- #region fish-of
/-- The fish of that monad, "g after f": run `f`, apply `g` inside, flatten. -/
def after (adj : Adjunction L R) {x y z : D}
    (g : y ⟶ R.obj (L.obj z)) (f : x ⟶ R.obj (L.obj y)) : x ⟶ R.obj (L.obj z) :=
  R.map (eval adj (L.obj z)) ⊚ R.map (L.map g) ⊚ f
-- #endregion
end

/-! ## First example: lists -/

-- #region list-monad
/-- The multiplication is the `join` of Lecture I 10.1: join a list of lists with `++`. -/
theorem list_join (X : Type) : (monadOf freeForget).μ.app X = @listJoin X := by
  funext xss
  show multiply (lists X) xss = listJoin xss
  induction xss with
  | nil => rfl
  | cons xs xss ih => exact congrArg (List.append xs) ih

/-- The unit is `x ↦ [x]`, and the functor is `List` with `List.map`. -/
example (X : Type) : (monadOf freeForget).η.app X = fun x => [x] := rfl
example (X Y : Type) (f : X → Y) : (U.comp F).map f = List.map f := rfl
-- #endregion

/-! ## Second example: currying -/

-- #region curry
/-- `L`: pair with a fixed `S`. -/
def pairWith (S : Type) : Functor Type Type where
  obj A := A × S
  map f := fun p => (f p.1, p.2)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `R`: functions from a fixed `S`. -/
def from_ (S : Type) : Functor Type Type where
  obj B := S → B
  map g := fun h s => g (h s)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Pairing is left adjoint to "functions from". -/
def curryAdj (S : Type) : Adjunction (pairWith S) (from_ S) where
  unit   := { app := fun _ a s => (a, s),  naturality := fun _ => rfl }
  counit := { app := fun _ p => p.1 p.2,   naturality := fun _ => rfl }   -- p.1 is a function
  triangle_left  _ := rfl
  triangle_right _ := rfl
-- #endregion

-- #region state-monad
/-- The monad of this adjunction is the state monad of Lecture I 10.1, piece by piece. -/
example (S A : Type)   : ((from_ S).comp (pairWith S)).obj A = State S A := rfl
example (S A : Type)   : (monadOf (curryAdj S)).η.app A = @State.ret S A := rfl
example (S A : Type)   : (monadOf (curryAdj S)).μ.app A = @State.join S A := rfl
example (S A B : Type) (f : A → B) :
    ((from_ S).comp (pairWith S)).map f = @State.map S A B f := rfl
-- #endregion

/-! ## Forgetting other things -/

-- #region pointed
/-- A pointed type: a type with one chosen element. -/
structure Pointed where
  Carrier : Type
  point : Carrier

/-- An arrow of pointed types sends the chosen element to the chosen element. -/
structure PointedHom (P Q : Pointed) where
  toFun : P.Carrier → Q.Carrier
  map_point : toFun P.point = Q.point
-- #endregion

theorem PointedHom.ext {P Q : Pointed} {g h : PointedHom P Q} (e : g.toFun = h.toFun) : g = h := by
  cases g; cases h; cases e; rfl

instance pointedCategory : Category Pointed where
  Hom := PointedHom
  id P := ⟨fun p => p, rfl⟩
  comp g f := ⟨fun p => g.toFun (f.toFun p), by rw [f.map_point, g.map_point]⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

-- #region pointed-functors
def forgetPoint : Functor Pointed Type where
  obj P := P.Carrier
  map h := h.toFun
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Add a new element and choose it. -/
def addPoint : Functor Type Pointed where
  obj X := ⟨Option X, none⟩
  map f := ⟨Option.map f, rfl⟩
  map_id X := PointedHom.ext (funext fun o => by cases o <;> rfl)
  map_comp g f := PointedHom.ext (funext fun o => by cases o <;> rfl)

/-- Evaluate: a real element is itself, and `none` becomes the chosen one. -/
def orPoint (P : Pointed) : Option P.Carrier → P.Carrier
  | some p => p
  | none   => P.point
-- #endregion

-- #region preorders
/-- A preorder: a relation that is reflexive and transitive. -/
structure Pre where
  Carrier : Type
  le : Carrier → Carrier → Prop
  refl : ∀ a, le a a
  trans : ∀ {a b c}, le a b → le b c → le a c

/-- An arrow of preorders: a monotone function. -/
structure Monotone (P Q : Pre) where
  toFun : P.Carrier → Q.Carrier
  mono : ∀ {a b}, P.le a b → Q.le (toFun a) (toFun b)
-- #endregion

theorem Monotone.ext {P Q : Pre} {g h : Monotone P Q} (e : g.toFun = h.toFun) : g = h := by
  cases g; cases h; cases e; rfl

instance preCategory : Category Pre where
  Hom := Monotone
  id _ := ⟨fun a => a, fun h => h⟩
  comp g f := ⟨fun a => g.toFun (f.toFun a), fun h => g.mono (f.mono h)⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

-- #region preorder-functors
def forgetOrder : Functor Pre Type where
  obj P := P.Carrier
  map h := h.toFun
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The least possible order: `a ≤ b` only if `a = b`. -/
def discrete : Functor Type Pre where
  obj X := ⟨X, fun a b => a = b, fun _ => rfl, Eq.trans⟩
  map f := ⟨f, fun h => congrArg f h⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The greatest possible order: `a ≤ b` always. -/
def chaotic : Functor Type Pre where
  obj X := ⟨X, fun _ _ => True, fun _ => trivial, fun _ _ => trivial⟩
  map f := ⟨f, fun _ => trivial⟩
  map_id _ := rfl
  map_comp _ _ := rfl
-- #endregion

-- #region discrete-adj
/-- The free preorder on a type relates nothing. Unit and counit do nothing to elements. -/
def discreteAdj : Adjunction discrete forgetOrder where
  unit := { app := fun _ x => x, naturality := fun _ => rfl }
  counit :=
    { app := fun P => ⟨fun x => x, fun {a b} (h : a = b) => h ▸ P.refl a⟩
      naturality := fun _ => rfl }
  triangle_left _ := rfl
  triangle_right _ := rfl
-- #endregion

/-! ## For the exercises -/

-- #region halves
/-- Half of `n`, rounded up. (`Up` is the order of the natural numbers as a category, from I 10.1.) -/
def half : Functor Up Up where
  obj n := ⟨(n.val + 1) / 2⟩
  map f := ⟨by have := f.down; show (_ + 1) / 2 ≤ (_ + 1) / 2; omega⟩
  map_id _ := rfl
  map_comp _ _ := rfl

def double : Functor Up Up where
  obj k := ⟨2 * k.val⟩
  map f := ⟨by have := f.down; show 2 * _ ≤ 2 * _; omega⟩
  map_id _ := rfl
  map_comp _ _ := rfl
-- #endregion

-- #region parity
/-- Two elements with 1 + 1 = 0. Written with `Bool`: `true` is 1, and the operation is "exactly one". -/
def parity : Mon := ⟨Bool, xor, false, by decide, by decide, by decide⟩
-- #endregion

-- #region average
/-- Pairs (total, count), added entry by entry. -/
def totals : Mon :=
  ⟨Nat × Nat, fun p q => (p.1 + q.1, p.2 + q.2), (0, 0),
   fun _ => Prod.ext (Nat.zero_add _) (Nat.zero_add _), fun _ => rfl,
   fun _ _ _ => Prod.ext (Nat.add_assoc _ _ _) (Nat.add_assoc _ _ _)⟩

def total : F.obj Nat ⟶ totals := toLeft freeForget (fun x : Nat => ((x, 1) : Nat × Nat))

example : total.toFun [2, 4, 9] = ((15, 3) : Nat × Nat) := rfl
-- #endregion

end Cats.II.L6_2
