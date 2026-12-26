/-
Lecture III 4.2: SOLUTIONS.
-/
import Cats.III.L4_2.Defs
namespace Cats.III.L4_2.Solutions
open Cats Cats.III.L4_2
open Cats.I.L10_1 (MonadOn listJoin)
open Cats.II.L3_2 (Mon natAdd)
open Cats.II.L9_2 (IsAlgebra listM)

universe u v

/-! ### Lists and monoids -/

-- #region mul_unit
theorem mul_unit {M : Type} {σ : List M → M} (h : IsAlgebra listM ⟨M, σ⟩) (x : M) :
    σ [x, σ []] = x :=
  calc σ [x, σ []]
    _ = σ [σ [x], σ []]        := by rw [wrap h x]
    _ = σ (listJoin [[x], []]) := (flatten h [[x], []]).symm
    _ = σ [x]                  := rfl
    _ = x                      := wrap h x
-- #endregion

-- #region split_in_two
/-- For an honest `σ`, one kind of split decides about the second law: the split in two. -/
theorem split_in_two {M : Type} (σ : List M → M) (honest : ∀ x, σ [x] = x) :
    (∀ xss, σ (listJoin xss) = σ (xss.map σ)) ↔ (∀ xs ys, σ (xs ++ ys) = σ [σ xs, σ ys]) := by
  constructor
  · intro flat xs ys
    calc σ (xs ++ ys)
      _ = σ (listJoin [xs, ys]) := by show _ = σ (xs ++ (ys ++ [])); rw [List.append_nil]
      _ = σ [σ xs, σ ys]        := flat [xs, ys]
  · intro split xss
    induction xss with
    | nil => rfl                                        -- σ [] on both sides
    | cons xs xss ih =>
      calc σ (xs ++ listJoin xss)
        _ = σ [σ xs, σ (listJoin xss)]     := split xs _
        _ = σ [σ xs, σ (xss.map σ)]        := by rw [ih]
        _ = σ [σ [σ xs], σ (xss.map σ)]    := by rw [honest (σ xs)]
        _ = σ ([σ xs] ++ xss.map σ)        := (split [σ xs] _).symm
-- #endregion

/-! ### Other monads -/

-- #region step_action
/-- An action of the numbers with `+` is determined by what the number 1 does. -/
theorem step_action {X : Type} (σ : X × Nat → X) (h : IsAlgebra (writerM natAdd) ⟨X, σ⟩)
    (x : X) (n : Nat) : σ (x, n + 1) = σ (σ (x, n), 1) :=
  have mul := ((writer_algebra natAdd σ).mp h).2
  calc σ (x, n + 1)
    _ = σ (x, (1 + n : Nat)) := by rw [Nat.add_comm]
    _ = σ (σ (x, n), 1)   := mul x (1 : Nat) n
-- #endregion

-- #region one_element
/-- An algebra of the monad that keeps nothing has exactly one element. -/
theorem one_element {X : Type} (σ : Unit → X) (h : IsAlgebra forgetAllM ⟨X, σ⟩) (x : X) :
    x = σ () :=
  (congrFun h.unit x).symm
-- #endregion

/-! ### The category of algebras -/

section
variable {C : Type u} [Category.{u, v} C] {T : Functor C C}

-- #region laws_travel
/-- If `h` is an arrow of algebras with `h ∘ g = id` for some `g`, the laws travel along `h`. -/
theorem laws_travel (m : MonadOn T) {a b : Algebra T} (laws : IsAlgebra m a) (h : a ⟶ b)
    (g : b.carrier ⟶ a.carrier) (hg : h.arrow ⊚ g = 𝟙 b.carrier) : IsAlgebra m b := by
  -- T (T h) after T (T g) is an identity as well
  have hgT : T.map (T.map h.arrow) ⊚ T.map (T.map g) = 𝟙 (T.obj (T.obj b.carrier)) := by
    rw [← T.map_comp, ← T.map_comp, hg, T.map_id, T.map_id]
  -- the two laws, first after `h`, then with `h` cancelled on the right
  have unit' : (b.act ⊚ m.ret b.carrier) ⊚ h.arrow = h.arrow :=
    calc (b.act ⊚ m.ret b.carrier) ⊚ h.arrow
      _ = b.act ⊚ (m.ret b.carrier ⊚ h.arrow)      := Category.assoc _ _ _
      _ = b.act ⊚ (T.map h.arrow ⊚ m.ret a.carrier) := by rw [m.ret_nat]
      _ = (b.act ⊚ T.map h.arrow) ⊚ m.ret a.carrier := (Category.assoc _ _ _).symm
      _ = (h.arrow ⊚ a.act) ⊚ m.ret a.carrier       := by rw [h.comm]
      _ = h.arrow ⊚ (a.act ⊚ m.ret a.carrier)       := Category.assoc _ _ _
      _ = h.arrow ⊚ 𝟙 a.carrier                     := congrArg (h.arrow ⊚ ·) laws.unit
      _ = h.arrow                                   := Category.comp_id _
  have mult' : (b.act ⊚ m.join b.carrier) ⊚ T.map (T.map h.arrow)
      = (b.act ⊚ T.map b.act) ⊚ T.map (T.map h.arrow) :=
    calc (b.act ⊚ m.join b.carrier) ⊚ T.map (T.map h.arrow)
      _ = b.act ⊚ (m.join b.carrier ⊚ T.map (T.map h.arrow)) := Category.assoc _ _ _
      _ = b.act ⊚ (T.map h.arrow ⊚ m.join a.carrier) := by rw [m.join_nat]
      _ = (b.act ⊚ T.map h.arrow) ⊚ m.join a.carrier := (Category.assoc _ _ _).symm
      _ = (h.arrow ⊚ a.act) ⊚ m.join a.carrier       := by rw [h.comm]
      _ = h.arrow ⊚ (a.act ⊚ m.join a.carrier)       := Category.assoc _ _ _
      _ = h.arrow ⊚ (a.act ⊚ T.map a.act)            := congrArg (h.arrow ⊚ ·) laws.mult
      _ = (h.arrow ⊚ a.act) ⊚ T.map a.act            := (Category.assoc _ _ _).symm
      _ = (b.act ⊚ T.map h.arrow) ⊚ T.map a.act      := by rw [h.comm]
      _ = b.act ⊚ (T.map h.arrow ⊚ T.map a.act)      := Category.assoc _ _ _
      _ = b.act ⊚ (T.map b.act ⊚ T.map (T.map h.arrow)) := by rw [← T.map_comp, h.comm, T.map_comp]
      _ = (b.act ⊚ T.map b.act) ⊚ T.map (T.map h.arrow) := (Category.assoc _ _ _).symm
  constructor
  · calc b.act ⊚ m.ret b.carrier
      _ = ((b.act ⊚ m.ret b.carrier) ⊚ h.arrow) ⊚ g := by rw [Category.assoc, hg, Category.comp_id]
      _ = 𝟙 b.carrier                               := by rw [unit', hg]
  · calc b.act ⊚ m.join b.carrier
      _ = ((b.act ⊚ m.join b.carrier) ⊚ T.map (T.map h.arrow)) ⊚ T.map (T.map g) := by
          rw [Category.assoc, hgT, Category.comp_id]
      _ = b.act ⊚ T.map b.act := by rw [mult', Category.assoc, hgT, Category.comp_id]
-- #endregion

/-! ### The adjunction -/

-- #region unit_upstairs
/-- `η` is an arrow of algebras from `(a, σ)` to the free algebra only if `σ` can be undone. -/
theorem unit_upstairs (m : MonadOn T) (a : EM m) :
    (m.ret a.alg.carrier ⊚ a.alg.act = m.join a.alg.carrier ⊚ T.map (m.ret a.alg.carrier))
      ↔ m.ret a.alg.carrier ⊚ a.alg.act = 𝟙 (T.obj a.alg.carrier) := by
  rw [m.join_map_ret]
-- #endregion

-- #region extend
/-- From an arrow of `C` to an arrow of algebras out of the free one. -/
def extend (m : MonadOn T) {a : C} (b : EM m) (q : a ⟶ b.alg.carrier) : freeAlg m a ⟶ b where
  arrow := b.alg.act ⊚ T.map q
  comm :=
    calc (b.alg.act ⊚ T.map q) ⊚ m.join a
      _ = b.alg.act ⊚ (T.map q ⊚ m.join a)                       := Category.assoc _ _ _
      _ = b.alg.act ⊚ (m.join b.alg.carrier ⊚ T.map (T.map q))   := by rw [m.join_nat]
      _ = (b.alg.act ⊚ m.join b.alg.carrier) ⊚ T.map (T.map q)   := (Category.assoc _ _ _).symm
      _ = (b.alg.act ⊚ T.map b.alg.act) ⊚ T.map (T.map q)        := congrArg (· ⊚ _) b.laws.mult
      _ = b.alg.act ⊚ (T.map b.alg.act ⊚ T.map (T.map q))        := Category.assoc _ _ _
      _ = b.alg.act ⊚ T.map (b.alg.act ⊚ T.map q)                := by rw [T.map_comp]

/-- Wrapping, then the extension: `q` again. -/
theorem extend_wrap (m : MonadOn T) {a : C} (b : EM m) (q : a ⟶ b.alg.carrier) :
    (extend m b q).arrow ⊚ m.ret a = q :=
  calc (b.alg.act ⊚ T.map q) ⊚ m.ret a
    _ = b.alg.act ⊚ (T.map q ⊚ m.ret a)              := Category.assoc _ _ _
    _ = b.alg.act ⊚ (m.ret b.alg.carrier ⊚ q)        := by rw [m.ret_nat]
    _ = (b.alg.act ⊚ m.ret b.alg.carrier) ⊚ q        := (Category.assoc _ _ _).symm
    _ = 𝟙 b.alg.carrier ⊚ q                          := congrArg (· ⊚ q) b.laws.unit
    _ = q                                            := Category.id_comp _

/-- There is no other one: an arrow of algebras is the extension of what it does after `η`. -/
theorem extend_unique (m : MonadOn T) {a : C} (b : EM m) (h : freeAlg m a ⟶ b) :
    extend m b (h.arrow ⊚ m.ret a) = h :=
  let k : T.obj a ⟶ b.alg.carrier := h.arrow
  have square : k ⊚ m.join a = b.alg.act ⊚ T.map k := h.comm
  Algebra.Hom.ext <|
  calc b.alg.act ⊚ T.map (k ⊚ m.ret a)
    _ = b.alg.act ⊚ (T.map k ⊚ T.map (m.ret a)) := by rw [T.map_comp]
    _ = (b.alg.act ⊚ T.map k) ⊚ T.map (m.ret a) := (Category.assoc _ _ _).symm
    _ = (k ⊚ m.join a) ⊚ T.map (m.ret a)        := by rw [square]
    _ = k ⊚ (m.join a ⊚ T.map (m.ret a))        := Category.assoc _ _ _
    _ = k                                       := by rw [m.join_map_ret, Category.comp_id]
-- #endregion
end

-- #region first_only
/-- With "keep the first" as flattening, two of the three laws still hold … -/
theorem first_outside {X : Type} (xs : List X) : firstOnly [xs] = xs := rfl

theorem first_square {X : Type} (xsss : List (List (List X))) :
    firstOnly (firstOnly xsss) = firstOnly (xsss.map firstOnly) := by
  cases xsss <;> rfl

/-- … and the third, which is the first triangle identity, does not. -/
theorem first_inside : firstOnly ([1, 2].map fun x => [x]) ≠ [1, 2] := by decide
-- #endregion

end Cats.III.L4_2.Solutions
