/-
Lecture II 3.2: EXERCISES. Replace each `sorry` with a proof.

Open the `lean/` folder in an editor with Lean support, or run `lake build` in it.
A finished exercise makes the "declaration uses `sorry`" warning disappear.

From `Defs.lean`, for `M N : Mon` and an arrow `h : M ⟶ N`:
  `M.mul a b`, `M.one`                         the operation and the unit
  `M.one_mul a`, `M.mul_one a`, `M.mul_assoc a b c`   the laws
  `h.toFun a`                                  the function, applied to an element
  `h.map_one : h.toFun M.one = N.one`
  `h.map_mul a b : h.toFun (M.mul a b) = N.mul (h.toFun a) (h.toFun b)`
  `MonHom.ext : g.toFun = h.toFun → g = h`
  `free.factor N q`, `free.unique N g h`       the two halves of `free : IsFree F p`

Tactics that are enough for this file:
  `calc a = b := p` then `_ = c := q`   chain equations, as on paper
  `rw [h]`, `rw [← h]`   rewrite with an equation, left to right or right to left
  `funext x`             to show that two functions are equal, show it at an arbitrary x
  `congrFun h x`         from `h : p = q` get `p x = q x`
  `congrArg f h`         from `h : a = b` get `f a = f b`
  `obtain ⟨a, b⟩ := h`   take apart an "and" or an "exists"
  `induction xs with`    one goal per constructor, with an induction hypothesis
-/
import Cats.II.L3_2.Defs
namespace Cats.II.L3_2.Exercises
open Cats Cats.I.L2_1 Cats.II.L3_2

/-! ### Homomorphisms -/

-- #region surj_unit
theorem surj_unit {M N : Mon} (h : M.Carrier → N.Carrier)
    (mul : ∀ a b, h (M.mul a b) = N.mul (h a) (h b))
    (surj : ∀ n, ∃ m, h m = n) : h M.one = N.one := by
  sorry
-- #endregion

-- #region reflects_iso
theorem reflects_iso {M N : Mon} (h : M ⟶ N) (g : N.Carrier → M.Carrier)
    (gh : ∀ a, g (h.toFun a) = a) (hg : ∀ b, h.toFun (g b) = b) : IsIso h := by
  sorry
-- #endregion

-- #region no_section
/-- Suppose every non-empty type had a chosen element, and every function respected the choice. -/
theorem no_section (e : (X : Type) → [Nonempty X] → X)
    (respects : ∀ {X Y : Type} [Nonempty X] [Nonempty Y] (f : X → Y), f (e X) = e Y) :
    False := by
  sorry
-- #endregion

/-! ### The universal property -/

-- #region nat_free
/-- `m · m · … · m`, with `n` factors. -/
def pow (N : Mon) (m : N.Carrier) : Nat → N.Carrier
  | 0     => N.one
  | n + 1 => N.mul (pow N m n) m

theorem pow_add (N : Mon) (m : N.Carrier) (a b : Nat) :
    pow N m (a + b) = N.mul (pow N m a) (pow N m b) := by
  sorry

theorem nat_free : IsFree natAdd (fun (_ : Unit) => (1 : Nat)) where
  factor N q := ⟨⟨pow N (q ()), rfl, pow_add N (q ())⟩, by
    funext x
    exact N.one_mul (q ())⟩
  unique N g h same := by
    sorry
-- #endregion

-- #region generators_apart
theorem generators_apart {X : Type} [DecidableEq X] {F : Mon} {p : X ⟶ U.obj F}
    (free : IsFree F p) {x y : X} (same : p x = p y) : x = y := by
  sorry
-- #endregion

-- #region fusion
theorem fusion {X : Type} {M N : Mon} (h : M ⟶ N) (q : X → M.Carrier) :
    h ⊚ foldHom M q = foldHom N (fun x => h.toFun (q x)) := by
  sorry
-- #endregion

-- #region free_functor
/-- What a function on generators does to lists. -/
def freeMap {X Y : Type} (f : X → Y) : lists X ⟶ lists Y :=
  foldHom (lists Y) (fun x => [f x])

theorem freeMap_id (X : Type) : freeMap (fun x : X => x) = 𝟙 (lists X) := by
  sorry

theorem freeMap_comp {X Y Z : Type} (g : Y → Z) (f : X → Y) :
    freeMap (fun x => g (f x)) = freeMap g ⊚ freeMap f := by
  sorry
-- #endregion

-- #region free_iso
theorem free_iso {X : Type} {F G : Mon} {p : X ⟶ U.obj F} {q : X ⟶ U.obj G}
    (hF : IsFree F p) (hG : IsFree G q) :
    ∃ i : F ⟶ G, IsIso i ∧ U.map i ⊚ p = q := by
  sorry
-- #endregion

/-! ### Quotients -/

-- #region quot_iso
/-- A surjective homomorphism shows its target as a quotient of its source. -/
theorem quot_iso {M N : Mon} (h : M ⟶ N) (surj : ∀ n, ∃ m, h.toFun m = n) :
    ∃ i : (kernel h).quot ⟶ N, IsIso i := by
  sorry
-- #endregion

end Cats.II.L3_2.Exercises
