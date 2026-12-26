/-
Lecture III 5.1: SOLUTIONS.
-/
import Cats.III.L5_1.Defs
namespace Cats.III.L5_1.Solutions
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
  let k : a.of ⟶ T.obj b.of := f
  show m.join b.of ⊚ (T.map (𝟙 (T.obj b.of)) ⊚ (m.ret (T.obj b.of) ⊚ k)) = k
  rw [T.map_id, Category.id_comp, ← Category.assoc, m.join_ret, Category.id_comp]
-- #endregion

-- #region compare_full
/-- An arrow between free algebras, restricted to wrapped elements, is a program. -/
def toProgram (m : MonadOn T) {a b : Kl m} (h : (compareT m).obj a ⟶ (compareT m).obj b) : a ⟶ b :=
  (h.arrow ⊚ m.ret a.of : a.of ⟶ T.obj b.of)

theorem program_back (m : MonadOn T) {a b : Kl m} (f : a ⟶ b) :
    toProgram m ((compareT m).map f) = f := by
  let k : a.of ⟶ T.obj b.of := f
  show (m.join b.of ⊚ T.map k) ⊚ m.ret a.of = k
  rw [Category.assoc, m.ret_nat, ← Category.assoc, m.join_ret, Category.id_comp]

theorem algebra_back (m : MonadOn T) {a b : Kl m} (h : (compareT m).obj a ⟶ (compareT m).obj b) :
    (compareT m).map (toProgram m h) = h := by
  let k : T.obj a.of ⟶ T.obj b.of := h.arrow
  have square : k ⊚ m.join a.of = m.join b.of ⊚ T.map k := h.comm
  apply Algebra.Hom.ext
  show m.join b.of ⊚ T.map (k ⊚ m.ret a.of) = k
  rw [T.map_comp, ← Category.assoc, ← square, Category.assoc, m.join_map_ret, Category.comp_id]
-- #endregion
end

/-! ### Operations and functors -/

-- #region pack_unpack
theorem unpack_pack {S : Signature} {X : Type} (ops : S.Ops X) : unpack (pack ops) = ops := rfl
theorem pack_unpack {S : Signature} {X : Type} (σ : S.functor.obj X → X) : pack (unpack σ) = σ := rfl

/-- One square for the functor is one equation for each operation. -/
theorem hom_iff {S : Signature} {X Y : Type} (ops : S.Ops X) (ops' : S.Ops Y) (f : X → Y) :
    f ∘ pack ops = pack ops' ∘ S.functor.map f
      ↔ ∀ o v, f (ops o v) = ops' o (fun i => f (v i)) :=
  ⟨fun h o v => congrFun h ⟨o, v⟩, fun h => funext fun ⟨o, v⟩ => h o v⟩
-- #endregion

/-! ### Laws -/

-- #region group_laws
def g1 {X : Type} : grpSig.Term X := .op .unit none'
def gmul {X : Type} (s t : grpSig.Term X) : grpSig.Term X := .op .mul (pair s t)
def ginv {X : Type} (t : grpSig.Term X) : grpSig.Term X := .op .inv (one' t)

/-- `x⁻¹ · x = e` and `x · x⁻¹ = e`, each with one variable. -/
def invLeft  : Law grpSig := ⟨1, gmul (ginv (.var 0)) (.var 0), g1⟩
def invRight : Law grpSig := ⟨1, gmul (.var 0) (ginv (.var 0)), g1⟩

theorem int_invLeft  : invLeft.Holds addition  := funext fun (v : Pow Int 1) => Int.add_left_neg (v 0)
theorem int_invRight : invRight.Holds addition := funext fun (v : Pow Int 1) => Int.add_right_neg (v 0)
-- #endregion

-- #region one_side
/-- In a monoid, an operation that undoes on the left also undoes on the right. -/
theorem one_side (M : Mon) (inv : M.Carrier → M.Carrier)
    (left : ∀ x, M.mul (inv x) x = M.one) (x : M.Carrier) : M.mul x (inv x) = M.one :=
  let y := inv x
  let z := inv y
  calc M.mul x y
    _ = M.mul M.one (M.mul x y)          := (M.one_mul _).symm
    _ = M.mul (M.mul z y) (M.mul x y)    := by rw [left y]            -- z undoes y
    _ = M.mul z (M.mul (M.mul y x) y)    := by rw [M.mul_assoc, M.mul_assoc]
    _ = M.mul z y                        := by rw [left x, M.one_mul] -- y undoes x
    _ = M.one                            := left y
-- #endregion

-- #region hom_inverse
/-- An element has at most one inverse: a left one and a right one are equal. -/
theorem inverse_unique (M : Mon) {x y z : M.Carrier}
    (left : M.mul y x = M.one) (right : M.mul x z = M.one) : y = z :=
  calc y
    _ = M.mul y (M.mul x z) := by rw [right, M.mul_one]
    _ = M.mul (M.mul y x) z := (M.mul_assoc _ _ _).symm
    _ = z                   := by rw [left, M.one_mul]

/-- A homomorphism of monoids respects inverses, without being asked. -/
theorem hom_inverse {M N : Mon} (h : M ⟶ N) {x y : M.Carrier} {z : N.Carrier}
    (undo : M.mul y x = M.one) (undo' : N.mul (h.toFun x) z = N.one) : h.toFun y = z :=
  inverse_unique N (by rw [← h.map_mul, undo, h.map_one]) undo'
-- #endregion

-- #region four_factors
section
variable {M : Type} (mul : M × M → M)

/-- Two arrows from the fourth power to the third: multiply at the front, or at the back. -/
def atFront : M × M × M × M → M × M × M := fun (w, x, y, z) => (mul (w, x), y, z)
def atBack  : M × M × M × M → M × M × M := fun (w, x, y, z) => (w, x, mul (y, z))

/-- `((w·x)·y)·z = w·(x·(y·z))`, from the law at the third power, used twice. -/
theorem four_factors (law : mul ∘ firstTwo mul = mul ∘ lastTwo mul) :
    mul ∘ firstTwo mul ∘ atFront mul = mul ∘ lastTwo mul ∘ atBack mul :=
  calc mul ∘ firstTwo mul ∘ atFront mul
    _ = mul ∘ lastTwo mul ∘ atFront mul := congrArg (· ∘ atFront mul) law      -- the law, after `atFront`
    _ = mul ∘ firstTwo mul ∘ atBack mul := rfl                                 -- both are (w·x)·(y·z)
    _ = mul ∘ lastTwo mul ∘ atBack mul  := congrArg (· ∘ atBack mul) law       -- the law, after `atBack`
end
-- #endregion

end Cats.III.L5_1.Solutions
