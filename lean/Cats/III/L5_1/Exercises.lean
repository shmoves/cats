/-
Lecture III 5.1: EXERCISES. Replace each `sorry` with a proof or a definition.

Open the `lean/` folder in an editor with Lean support, or run `lake build` in it.
A finished exercise makes the "declaration uses `sorry`" warning disappear.

From `Defs.lean`, for a monad `m` with functor `T`:
  `klFree m`, `klForget m`, `klAdj m`      the Kleisli adjunction. `pureArrow m f` is `m.ret _ ⊚ f`
  `klCounit m b`                           its counit: as an arrow of `C`, the identity on `T b`
  `compareT m`                             from programs to free algebras. On arrows: `m.join _ ⊚ T.map f`
From I 10.1:
  `m.ret_nat f      : T.map f ⊚ m.ret _ = m.ret _ ⊚ f`
  `m.join_ret a     : m.join a ⊚ m.ret (T.obj a) = 𝟙 _`
  `m.join_map_ret a : m.join a ⊚ T.map (m.ret a) = 𝟙 _`
For operations:
  `Pow X n`, `none'`, `one' x`, `pair x y` the powers of `X`, and elements of the first three
  `S.Ops X`, `S.functor`, `pack`, `unpack` operations, their functor, and both directions

Tactics that are enough for this file:
  `calc a = b := p` then `_ = c := q`   chain equations, as on paper
  `rw [h]`, `rw [← h]`   rewrite with an equation, left to right or right to left
  `show …`               write the goal in another form that computes to the same
  `rfl`                  both sides compute to the same
  `congrArg f h`         from `h : p = q` get `f p = f q`
  `congrFun h x`         from `h : p = q` get `p x = q x`
-/
import Cats.III.L5_1.Defs
namespace Cats.III.L5_1.Exercises
open Cats Cats.III.L5_1
open Cats.I.L10_1 (MonadOn Kl)
open Cats.II.L3_2 (Mon MonHom)
open Cats.III.L4_2 (freeAlg)

universe u v

/-! ### Two adjunctions for one monad -/

section
variable {C : Type u} [Category.{u, v} C] {T : Functor C C}

-- #region factor
/-- Every program `f` is a program without effect, followed by the counit. -/
theorem factor (m : MonadOn T) {a b : Kl m} (f : a ⟶ b) :
    klCounit m b ⊚ (klFree m).map (B := T.obj b.of) f = f := by
  sorry
-- #endregion

-- #region compare_full
/-- An arrow between free algebras, restricted to wrapped elements, is a program. -/
def toProgram (m : MonadOn T) {a b : Kl m} (h : (compareT m).obj a ⟶ (compareT m).obj b) : a ⟶ b :=
  sorry

theorem program_back (m : MonadOn T) {a b : Kl m} (f : a ⟶ b) :
    toProgram m ((compareT m).map f) = f := by
  sorry

theorem algebra_back (m : MonadOn T) {a b : Kl m} (h : (compareT m).obj a ⟶ (compareT m).obj b) :
    (compareT m).map (toProgram m h) = h := by
  sorry
-- #endregion
end

/-! ### Operations and functors -/

-- #region pack_unpack
theorem unpack_pack {S : Signature} {X : Type} (ops : S.Ops X) : unpack (pack ops) = ops := by
  sorry
theorem pack_unpack {S : Signature} {X : Type} (σ : S.functor.obj X → X) : pack (unpack σ) = σ := by
  sorry

/-- One square for the functor is one equation for each operation. -/
theorem hom_iff {S : Signature} {X Y : Type} (ops : S.Ops X) (ops' : S.Ops Y) (f : X → Y) :
    f ∘ pack ops = pack ops' ∘ S.functor.map f
      ↔ ∀ o v, f (ops o v) = ops' o (fun i => f (v i)) := by
  sorry
-- #endregion

/-! ### Laws -/

-- #region group_laws
def g1 {X : Type} : grpSig.Term X := .op .unit none'
def gmul {X : Type} (s t : grpSig.Term X) : grpSig.Term X := .op .mul (pair s t)
def ginv {X : Type} (t : grpSig.Term X) : grpSig.Term X := .op .inv (one' t)

/-- `x⁻¹ · x = e` and `x · x⁻¹ = e`. How many variables? Which two expressions? -/
def invLeft  : Law grpSig := sorry
def invRight : Law grpSig := sorry

theorem int_invLeft  : invLeft.Holds addition  := sorry
theorem int_invRight : invRight.Holds addition := sorry
-- #endregion

-- #region one_side
/-- In a monoid, an operation that undoes on the left also undoes on the right. -/
theorem one_side (M : Mon) (inv : M.Carrier → M.Carrier)
    (left : ∀ x, M.mul (inv x) x = M.one) (x : M.Carrier) : M.mul x (inv x) = M.one := by
  sorry
-- #endregion

-- #region hom_inverse
/-- An element has at most one inverse: a left one and a right one are equal. -/
theorem inverse_unique (M : Mon) {x y z : M.Carrier}
    (left : M.mul y x = M.one) (right : M.mul x z = M.one) : y = z := by
  sorry

/-- A homomorphism of monoids respects inverses, without being asked. -/
theorem hom_inverse {M N : Mon} (h : M ⟶ N) {x y : M.Carrier} {z : N.Carrier}
    (undo : M.mul y x = M.one) (undo' : N.mul (h.toFun x) z = N.one) : h.toFun y = z := by
  sorry
-- #endregion

-- #region four_factors
section
variable {M : Type} (mul : M × M → M)

/-- Two arrows from the fourth power to the third: multiply at the front, or at the back. -/
def atFront : M × M × M × M → M × M × M := fun (w, x, y, z) => (mul (w, x), y, z)
def atBack  : M × M × M × M → M × M × M := fun (w, x, y, z) => (w, x, mul (y, z))

/-- `((w·x)·y)·z = w·(x·(y·z))`, from the law at the third power, used twice. -/
theorem four_factors (law : mul ∘ firstTwo mul = mul ∘ lastTwo mul) :
    mul ∘ firstTwo mul ∘ atFront mul = mul ∘ lastTwo mul ∘ atBack mul := by
  sorry
end
-- #endregion

end Cats.III.L5_1.Exercises
