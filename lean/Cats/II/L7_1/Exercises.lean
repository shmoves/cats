/-
Lecture II 7.1: EXERCISES. Replace each `sorry` with a proof or a definition.

Open the `lean/` folder in VS Code (with the Lean 4 extension), or run `lake build` in it.
A finished exercise makes the "declaration uses `sorry`" warning disappear.

From `Defs.lean`:
  `C : CofishComonad W`   `C.extract`, `C.cofish f g`, the laws `C.extract_cofish f`,
                          `C.cofish_extract f`, `C.cofish_assoc f g h`, `C.cofish_post f g k`
  `D : DupComonad W`      `D.map f w`, `D.extract w`, `D.duplicate w`, the laws
                          `D.map_id w`, `D.map_comp g f w`, `D.extract_map f w`, `D.duplicate_map f w`,
                          `D.extract_duplicate w`, `D.map_extract_duplicate w`, `D.duplicate_duplicate w`
  `D.toExtend.extend f w` is `D.map f (D.duplicate w)`, by definition

Tactics that are enough for this file:
  `rw [h]`, `funext x`, `congrFun h x`, `congrArg f h`   as in part I
  `calc`                               a chain of equations
  `rw [h₁] at h₂`                      rewrite in a hypothesis
  `Prod.ext h₁ h₂`                     two pairs are equal when both parts are
  `induction w with | last a => _ | more a w ih => _`   for the lists `NonEmpty`
-/
import Cats.II.L7_1.Defs
namespace Cats.II.L7_1.Exercises
open Cats Cats.II.L7_1

/-! ### Three presentations -/

-- #region from_cofish
/-- Extend, if only the co-fish is given. -/
def extendOf {W : Type → Type} (C : CofishComonad W) {A B : Type} (f : W A → B) : W A → W B :=
  sorry

theorem extract_extendOf {W : Type → Type} (C : CofishComonad W) {A B : Type}
    (f : W A → B) (w : W A) : C.extract (extendOf C f w) = f w := by
  sorry

theorem cofish_from_extendOf {W : Type → Type} (C : CofishComonad W) {A B X : Type}
    (f : W A → B) (g : W B → X) : (fun w => g (extendOf C f w)) = C.cofish f g := by
  sorry
-- #endregion

-- #region shape
/-- Erase all values. What is left is the shape. -/
def shape {W : Type → Type} (D : DupComonad W) {A : Type} (w : W A) : W Unit :=
  D.map (fun _ => ()) w

theorem extend_keeps_shape {W : Type → Type} (D : DupComonad W) {A B : Type}
    (f : W A → B) (w : W A) : shape D (D.toExtend.extend f w) = shape D w := by
  sorry
-- #endregion

/-! ### The environment -/

-- #region with_env
/-- Run `f` in an environment that is computed from the given one. -/
def withEnv {E E' A B : Type} (h : E → E') (f : Env E' A → B) : Env E A → B :=
  sorry

theorem withEnv_cofish {E E' A B C : Type} (h : E → E') (f : Env E' A → B) (g : Env E' B → C) :
    withEnv h (Env.cofish f g) = Env.cofish (withEnv h f) (withEnv h g) := by
  sorry
-- #endregion

-- #region env_unique
/-- Naturality alone decides what `extract` does. -/
theorem env_extract_unique {E : Type} (D : DupComonad (Env E))
    (same : ∀ {A B : Type} (f : A → B) (w : Env E A), D.map f w = (f w.1, w.2))
    {A : Type} (w : Env E A) : D.extract w = w.1 := by
  sorry

theorem env_duplicate_unique {E : Type} (D : DupComonad (Env E))
    (same : ∀ {A B : Type} (f : A → B) (w : Env E A), D.map f w = (f w.1, w.2))
    {A : Type} (w : Env E A) : D.duplicate w = (w, w.2) := by
  sorry
-- #endregion

/-! ### Streams -/

-- #region shift_invariant
/-- `extend f` does the same thing at every place. -/
theorem extend_tail {A B : Type} (f : Stream A → B) (s : Stream A) :
    Stream.extend f s.tail = (Stream.extend f s).tail := by
  sorry

/-- And everything that does the same at every place is `extend` of something. -/
theorem is_extend {A B : Type} (φ : Stream A → Stream B)
    (inv : ∀ s, φ s.tail = (φ s).tail) :
    ∀ s, φ s = Stream.extend (fun v => (φ v).head) s := by
  sorry
-- #endregion

/-! ### Other comonads -/

-- #region tails
/-- Every end of the list, the whole list first. -/
def tails {A : Type} : NonEmpty A → NonEmpty (NonEmpty A) :=
  sorry

theorem head_tails {A : Type} (w : NonEmpty A) : (tails w).head = w := by
  sorry

theorem map_head_tails {A : Type} (w : NonEmpty A) : (tails w).map NonEmpty.head = w := by
  sorry

theorem tails_tails {A : Type} (w : NonEmpty A) : tails (tails w) = (tails w).map tails := by
  sorry
-- #endregion

-- #region life
/-- A living cell stays alive with 2 or 3 living neighbours. A dead one comes alive with 3. -/
def life (w : Int × Int → Bool) : Bool :=
  sorry

def nextLife : (Int × Int → Bool) → (Int × Int → Bool) := (movesComonad plane).toExtend.extend life

-- When `life` is finished, remove the `--` in front of the next two lines.
-- #eval [(0, -1), (0, 0), (0, 1)].map (nextLife blinker)     -- all three should be alive
-- #eval [(-1, 0), (1, 0)].map (nextLife blinker)             -- both should be dead
-- #endregion

/-! ### Which functors, and how many -/

-- #region moves_back
/-- Every comonad on `A ↦ (E → A)` comes from a monoid of moves. -/
def movesOf {E : Type} (D : DupComonad (fun A => E → A))
    (same : ∀ {A B : Type} (f : A → B) (w : E → A), D.map f w = fun x => f (w x)) : Moves E :=
  sorry
-- #endregion

end Cats.II.L7_1.Exercises
