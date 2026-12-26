/-
Lecture II 7.1: solutions. Try `Exercises.lean` first.
-/
import Cats.II.L7_1.Defs
namespace Cats.II.L7_1.Solutions
open Cats Cats.II.L4_1 Cats.II.L7_1

/-! ### Three presentations -/

-- #region from_cofish
/-- Extend, if only the co-fish is given. -/
def extendOf {W : Type → Type} (C : CofishComonad W) {A B : Type}
    (f : W A → B) : W A → W B :=
  C.cofish f (fun v => v)

theorem extract_extendOf {W : Type → Type} (C : CofishComonad W) {A B : Type}
    (f : W A → B) (w : W A) : C.extract (extendOf C f w) = f w := by
  have h : C.cofish f (fun v => C.extract v) =
      fun w => C.extract (C.cofish f (fun v => v) w) :=
    C.cofish_post f (fun v => v) C.extract
  calc C.extract (extendOf C f w)
    _ = C.cofish f C.extract w := (congrFun h w).symm
    _ = f w                    := congrFun (C.cofish_extract f) w

theorem cofish_from_extendOf {W : Type → Type} (C : CofishComonad W) {A B X : Type}
    (f : W A → B) (g : W B → X) :
    (fun w => g (extendOf C f w)) = C.cofish f g :=
  (C.cofish_post f (fun v => v) g).symm
-- #endregion

-- #region shape
/-- Erase all values. What is left is the shape. -/
def shape {W : Type → Type} (D : DupComonad W) {A : Type} (w : W A) : W Unit :=
  D.map (fun _ => ()) w

theorem extend_keeps_shape {W : Type → Type} (D : DupComonad W) {A B : Type}
    (f : W A → B) (w : W A) : shape D (D.toExtend.extend f w) = shape D w := by
  calc D.map (fun _ => ()) (D.map f (D.duplicate w))
    _ = D.map (fun _ => ()) (D.duplicate w) := by rw [← D.map_comp]
    _ = D.map (fun _ => ()) (D.map D.extract (D.duplicate w)) := by
          rw [← D.map_comp]
    _ = D.map (fun _ => ()) w := by rw [D.map_extract_duplicate]
-- #endregion

/-! ### The environment -/

-- #region with_env
/-- Run `f` in an environment that is computed from the given one. -/
def withEnv {E E' A B : Type} (h : E → E') (f : Env E' A → B) : Env E A → B :=
  fun w => f (w.1, h w.2)

theorem withEnv_cofish {E E' A B C : Type} (h : E → E')
    (f : Env E' A → B) (g : Env E' B → C) :
    withEnv h (Env.cofish f g) = Env.cofish (withEnv h f) (withEnv h g) := rfl
-- #endregion

-- #region env_unique
/-- Naturality alone decides what `extract` does. -/
theorem env_extract_unique {E : Type} (D : DupComonad (Env E))
    (same : ∀ {A B : Type} (f : A → B) (w : Env E A), D.map f w = (f w.1, w.2))
    {A : Type} (w : Env E A) : D.extract w = w.1 := by
  -- `w` is the pair `((), e)` with the constant function `w.1` mapped over it
  have h := D.extract_map (fun _ : Unit => w.1) ((), w.2)
  rw [same] at h
  exact h

theorem env_duplicate_unique {E : Type} (D : DupComonad (Env E))
    (same : ∀ {A B : Type} (f : A → B) (w : Env E A), D.map f w = (f w.1, w.2))
    {A : Type} (w : Env E A) : D.duplicate w = (w, w.2) := by
  have h₁ : (D.duplicate w).1 = w := by
    rw [← env_extract_unique D same, D.extract_duplicate]
  have h₂ : (D.duplicate w).2 = w.2 := by
    have h := D.map_extract_duplicate w
    rw [same] at h
    exact congrArg Prod.snd h
  exact Prod.ext h₁ h₂
-- #endregion

/-! ### Streams -/

-- #region shift_invariant
/-- `extend f` does the same thing at every place. -/
theorem extend_tail {A B : Type} (f : Stream A → B) (s : Stream A) :
    Stream.extend f s.tail = (Stream.extend f s).tail := by
  funext n
  show f (fun k => s (n + k + 1)) = f (fun k => s (n + 1 + k))
  congr
  funext k
  rw [Nat.add_right_comm]

/-- And everything that does the same at every place is `extend` of something. -/
theorem is_extend {A B : Type} (φ : Stream A → Stream B)
    (inv : ∀ s, φ s.tail = (φ s).tail) :
    ∀ s, φ s = Stream.extend (fun v => (φ v).head) s := by
  -- entry `n` of `φ s` is the head of `φ` of the stream seen from `n`
  have key : ∀ (n : Nat) (s : Stream A), φ s n = φ (fun k => s (n + k)) 0 := by
    intro n
    induction n with
    | zero => intro s; congr; funext k; exact congrArg s (Nat.zero_add k).symm
    | succ n ih =>
      intro s
      calc φ s (n + 1)
        _ = φ s.tail n                      := (congrFun (inv s) n).symm
        _ = φ (fun k => s.tail (n + k)) 0   := ih s.tail
        _ = φ (fun k => s (n + 1 + k)) 0    := by
              congr; funext k; exact congrArg s (Nat.add_right_comm n k 1)
  intro s
  funext n
  exact key n s
-- #endregion

/-! ### Other comonads -/

-- #region tails-def
/-- Every end of the list, the whole list first. -/
def tails {A : Type} : NonEmpty A → NonEmpty (NonEmpty A)
  | .last a   => .last (.last a)
  | .more a w => .more (.more a w) (tails w)

#guard tails (.more 1 (.more 2 (.last 3)))
  == .more (.more 1 (.more 2 (.last 3)))
      (.more (.more 2 (.last 3)) (.last (.last 3)))
-- #endregion

-- #region tails
theorem head_tails {A : Type} (w : NonEmpty A) : (tails w).head = w := by
  cases w <;> rfl

theorem map_head_tails {A : Type} (w : NonEmpty A) :
    (tails w).map NonEmpty.head = w := by
  induction w with
  | last a => rfl
  | more a w ih => exact congrArg (NonEmpty.more a) ih

theorem tails_tails {A : Type} (w : NonEmpty A) :
    tails (tails w) = (tails w).map tails := by
  induction w with
  | last a => rfl
  | more a w ih => exact congrArg (NonEmpty.more (tails (.more a w))) ih
-- #endregion

/-- With the functor laws and naturality, `NonEmpty` is a comonad. Lecture II 7.2 uses it. -/
def nonEmptyComonad : DupComonad NonEmpty where
  map := NonEmpty.map
  map_id w := by
    induction w with
    | last a => rfl
    | more a w ih => exact congrArg (NonEmpty.more a) ih
  map_comp g f w := by
    induction w with
    | last a => rfl
    | more a w ih => exact congrArg (NonEmpty.more (g (f a))) ih
  extract := NonEmpty.head
  duplicate := tails
  extract_map f w := by cases w <;> rfl
  duplicate_map f w := by
    induction w with
    | last a => rfl
    | more a w ih => exact congrArg (NonEmpty.more (NonEmpty.map f (.more a w))) ih
  extract_duplicate := head_tails
  map_extract_duplicate := map_head_tails
  duplicate_duplicate := tails_tails

/-! ### Which functors, and how many -/

-- #region moves_back
/-- Every comonad on `A ↦ (E → A)` comes from a monoid of moves. -/
def movesOf {E : Type} (D : DupComonad (fun A => E → A))
    (same : ∀ {A B : Type} (f : A → B) (w : E → A),
      D.map f w = fun x => f (w x)) : Moves E :=
  -- `ask` is the table in which every place contains its own name
  let ask : E → E := fun x => x
  -- naturality: what `duplicate` does to `ask` decides what it does to every `w`
  have key : ∀ {A : Type} (w : E → A),
      D.duplicate w = fun x y => w (D.duplicate ask x y) := by
    intro A w
    have h := D.duplicate_map w ask
    rw [same, same] at h
    rw [show (fun x => w (ask x)) = w from rfl] at h
    rw [h]
    funext x
    exact same w _
  have look : ∀ {A : Type} (w : E → A), D.extract w = w (D.extract ask) := by
    intro A w
    have h := D.extract_map w ask
    rw [same] at h
    exact h
  { stay := D.extract ask
    and := fun x y => D.duplicate ask x y
    stay_and := fun y => by
      have h := D.extract_duplicate ask
      rw [look] at h
      exact congrFun h y
    and_stay := fun x => by
      have h := D.map_extract_duplicate ask
      rw [same] at h
      have h' := congrFun h x
      rw [look] at h'
      exact h'
    assoc := fun x y z => by
      have h := D.duplicate_duplicate ask
      rw [same, key (D.duplicate ask)] at h
      have h' := congrFun (congrFun (congrFun h x) y) z
      have e := congrFun (congrFun (key (D.duplicate ask x)) y) z
      exact h'.trans e }
-- #endregion

end Cats.II.L7_1.Solutions
