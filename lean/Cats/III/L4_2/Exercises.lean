/-
Lecture III 4.2: EXERCISES. Replace each `sorry` with a proof or a definition.

Open the `lean/` folder in an editor with Lean support, or run `lake build` in it.
A finished exercise makes the "declaration uses `sorry`" warning disappear.

From `Defs.lean`, for `h : IsAlgebra listM ⟨M, σ⟩`:
  `wrap h x      : σ [x] = x`                             first law, on elements
  `flatten h xss : σ (listJoin xss) = σ (xss.map σ)`      second law, on elements
  `writer_algebra N σ`                                    the laws of an action
  `freeAlg m a`, `freeT m`, `forgetT m`, `emAdj m`        free algebra, the two functors, the adjunction
From I 10.1, for a monad `m`:
  `m.ret a`, `m.join a`                                   the components of η and μ, with readable types
  `m.ret_nat f      : T.map f ⊚ m.ret _ = m.ret _ ⊚ f`
  `m.join_nat f     : T.map f ⊚ m.join _ = m.join _ ⊚ T.map (T.map f)`
  `m.join_ret a     : m.join a ⊚ m.ret (T.obj a) = 𝟙 _`
  `m.join_map_ret a : m.join a ⊚ T.map (m.ret a) = 𝟙 _`

Tactics that are enough for this file:
  `calc a = b := p` then `_ = c := q`   chain equations, as on paper
  `rw [h]`, `rw [← h]`   rewrite with an equation, left to right or right to left
  `induction xs with`    one case for `[]` and one for `x :: xs`
  `constructor`          split an "and" or an "if and only if" into two goals
  `cases xs <;> rfl`     distinguish the cases, and compute in each of them
  `congrFun h x`         from `h : p = q` get `p x = q x`
  `decide`               settle a statement about particular values by computing
-/
import Cats.III.L4_2.Defs
namespace Cats.III.L4_2.Exercises
open Cats Cats.III.L4_2
open Cats.I.L10_1 (MonadOn listJoin)
open Cats.II.L3_2 (Mon natAdd)
open Cats.II.L9_2 (IsAlgebra listM)

universe u v

/-! ### Lists and monoids -/

-- #region mul_unit
theorem mul_unit {M : Type} {σ : List M → M} (h : IsAlgebra listM ⟨M, σ⟩) (x : M) :
    σ [x, σ []] = x := by
  sorry
-- #endregion

-- #region split_in_two
/-- For an honest `σ`, one kind of split decides about the second law: the split in two. -/
theorem split_in_two {M : Type} (σ : List M → M) (honest : ∀ x, σ [x] = x) :
    (∀ xss, σ (listJoin xss) = σ (xss.map σ)) ↔ (∀ xs ys, σ (xs ++ ys) = σ [σ xs, σ ys]) := by
  sorry
-- #endregion

/-! ### Other monads -/

-- #region step_action
/-- An action of the numbers with `+` is determined by what the number 1 does. -/
theorem step_action {X : Type} (σ : X × Nat → X) (h : IsAlgebra (writerM natAdd) ⟨X, σ⟩)
    (x : X) (n : Nat) : σ (x, n + 1) = σ (σ (x, n), 1) := by
  sorry
-- #endregion

-- #region one_element
/-- An algebra of the monad that keeps nothing has exactly one element. -/
theorem one_element {X : Type} (σ : Unit → X) (h : IsAlgebra forgetAllM ⟨X, σ⟩) (x : X) :
    x = σ () := by
  sorry
-- #endregion

/-! ### The category of algebras -/

section
variable {C : Type u} [Category.{u, v} C] {T : Functor C C}

-- #region laws_travel
/-- If `h` is an arrow of algebras with `h ∘ g = id` for some `g`, the laws travel along `h`. -/
theorem laws_travel (m : MonadOn T) {a b : Algebra T} (laws : IsAlgebra m a) (h : a ⟶ b)
    (g : b.carrier ⟶ a.carrier) (hg : h.arrow ⊚ g = 𝟙 b.carrier) : IsAlgebra m b := by
  sorry
-- #endregion

/-! ### The adjunction -/

-- #region unit_upstairs
/-- `η` is an arrow of algebras from `(a, σ)` to the free algebra only if `σ` can be undone. -/
theorem unit_upstairs (m : MonadOn T) (a : EM m) :
    (m.ret a.alg.carrier ⊚ a.alg.act = m.join a.alg.carrier ⊚ T.map (m.ret a.alg.carrier))
      ↔ m.ret a.alg.carrier ⊚ a.alg.act = 𝟙 (T.obj a.alg.carrier) := by
  sorry
-- #endregion

-- #region extend
/-- From an arrow of `C` to an arrow of algebras out of the free one. -/
def extend (m : MonadOn T) {a : C} (b : EM m) (q : a ⟶ b.alg.carrier) : freeAlg m a ⟶ b where
  arrow := b.alg.act ⊚ T.map q
  comm := sorry

/-- Wrapping, then the extension: `q` again. -/
theorem extend_wrap (m : MonadOn T) {a : C} (b : EM m) (q : a ⟶ b.alg.carrier) :
    (extend m b q).arrow ⊚ m.ret a = q := by
  sorry

/-- There is no other one: an arrow of algebras is the extension of what it does after `η`. -/
theorem extend_unique (m : MonadOn T) {a : C} (b : EM m) (h : freeAlg m a ⟶ b) :
    extend m b (h.arrow ⊚ m.ret a) = h := by
  sorry
-- #endregion
end

-- #region first_only
/-- With "keep the first" as flattening, two of the three laws still hold … -/
theorem first_outside {X : Type} (xs : List X) : firstOnly [xs] = xs := sorry

theorem first_square {X : Type} (xsss : List (List (List X))) :
    firstOnly (firstOnly xsss) = firstOnly (xsss.map firstOnly) := by
  sorry

/-- … and the third, which is the first triangle identity, does not. -/
theorem first_inside : firstOnly ([1, 2].map fun x => [x]) ≠ [1, 2] := by
  sorry
-- #endregion

end Cats.III.L4_2.Exercises
