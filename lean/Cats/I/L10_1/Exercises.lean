/-
Lecture 10.1: EXERCISES. Replace each `sorry` with a proof or a definition.

Open the `lean/` folder in VS Code (with the Lean 4 extension), or run `lake build` in it.
A finished exercise makes the "declaration uses `sorry`" warning disappear.

Tactics that are enough for this file:
  `rfl`                        both sides compute to the same thing
  `rw [h]`, `rw [← h]`         rewrite with an equation, forwards or backwards
  `funext x`                   to show that two functions are equal, show it at an arbitrary x
  `congrFun h x`               from `h : p = q` get `p x = q x`
  `cases m with`               one goal per constructor
  `induction t with`           the same, plus induction hypotheses for the smaller parts
  `calc`                       a chain of equations, with a reason for each step
  `unfold d`                   replace the name `d` by its definition
  `omega`                      settle (in)equalities between sums of numbers, also with `% 2`
-/
import Cats.I.L10_1.Defs
namespace Cats.I.L10_1.Exercises
open Cats Cats.I.L10_1

universe u v

/-! ### Bind from the fish -/

-- #region from_fish
def bindOfFish {M : Type → Type} (F : FishMonad M) {A B : Type} (m : M A) (f : A → M B) : M B :=
  sorry

theorem bindOfFish_ret {M : Type → Type} (F : FishMonad M) {A B : Type} (a : A) (f : A → M B) :
    bindOfFish F (F.ret a) f = f a := by
  sorry

theorem fish_round_trip {M : Type → Type} (F : FishMonad M) {A B C : Type}
    (f : A → M B) (g : B → M C) :
    (fun a => bindOfFish F (f a) g) = F.fish f g := by
  sorry
-- #endregion

/-! ### Every monad is a functor -/

-- #region functor
theorem map_id_of_bind {M : Type → Type} (B : BindMonad M) {A : Type} (m : M A) :
    B.bind m (fun a => B.ret ((fun x => x) a)) = m := by
  sorry

theorem map_comp_of_bind {M : Type → Type} (B : BindMonad M) {A X Y : Type}
    (g : X → Y) (f : A → X) (m : M A) :
    B.bind (B.bind m (fun a => B.ret (f a))) (fun x => B.ret (g x))
      = B.bind m (fun a => B.ret (g (f a))) := by
  sorry
-- #endregion

/-! ### Except and Logged -/

-- #region except
def exceptMonad (E : Type) : BindMonad (Except E) where
  ret a  := .ok a
  bind   := excBind
  ret_bind _ _ := by sorry
  bind_ret m := by sorry
  bind_assoc m _ _ := by sorry
-- #endregion

-- #region logged
theorem logBind_eq {A B : Type} (m : Logged A) (f : A → Logged B) :
    logBind m f = logJoin (f m.1, m.2) := by
  sorry

theorem logJoin_assoc {A : Type} (mmm : Logged (Logged (Logged A))) :
    logJoin (logJoin mmm) = logJoin (logJoin mmm.1, mmm.2) := by
  sorry
-- #endregion

/-! ### State -/

-- #region state
theorem get_get {S : Type} :
    (State.bind State.get fun s₁ => State.bind State.get fun s₂ => State.ret (s₁, s₂))
      = (State.bind State.get fun s : S => State.ret (s, s)) := by
  sorry

theorem set_get {S : Type} (new : S) :
    (State.bind (State.set new) fun _ => State.get)
      = (State.bind (State.set new) fun _ => State.ret new) := by
  sorry

theorem set_set {S : Type} (x y : S) :
    (State.bind (State.set x) fun _ => State.set y) = State.set y := by
  sorry

theorem get_set {S : Type} :
    (State.bind State.get fun s : S => State.set s) = State.ret () := by
  sorry
-- #endregion

-- #region label
def labelDo {A : Type} : Tree A → State Nat (Tree Nat)
  | .leaf _ => do
    sorry
  | .node l r => do
    sorry

theorem label_same {A : Type} (t : Tree A) (s : Nat) : labelDo t s = labelPlain t s := by
  sorry
-- #endregion

/-! ### Pairs -/

-- #region pair
def pairMonad : JoinMonad (fun A => A × A) where
  map f p := (f p.1, f p.2)
  map_id _ := rfl
  map_comp _ _ _ := rfl
  ret a := sorry
  join pp := sorry
  map_ret _ _ := sorry
  map_join _ _ := sorry
  join_ret _ := sorry
  join_map_ret _ := sorry
  join_join _ := sorry
-- #endregion

/-! ### A functor without a lawful monad -/

-- #region const
/-- If a constant functor is a monad, any two elements of its value are equal. -/
theorem const_no_monad {R : Type} (M : MonadOn (constF R)) (x y : R) : x = y := by
  -- `η` at the type `R` is a function `e : R → R`, and `m` undoes it
  let e : R → R := M.η.app R
  let m : R → R := M.μ.app Unit
  have undo : ∀ r, m (e r) = r := fun r => congrFun (M.left_unit Unit) r
  -- naturality of `η` for the function that sends everything to `y`
  have same : e x = e y := congrFun (M.η.naturality (fun _ : R => y)) x
  sorry

theorem const_bool_no_monad (M : MonadOn (constF Bool)) : False := by
  sorry
-- #endregion

/-! ### Continuations -/

-- #region cont
def contMonad (R : Type) : BindMonad (Cont R) where
  ret a := sorry
  bind m f := sorry
  ret_bind _ _ := by sorry
  bind_ret _ := by sorry
  bind_assoc _ _ _ := by sorry
-- #endregion

/-! ### A monad on an order -/

-- #region order
theorem roundUp_mono {m n : Nat} (h : m ≤ n) : roundUp m ≤ roundUp n := by
  sorry

theorem le_roundUp (n : Nat) : n ≤ roundUp n := by
  sorry

theorem roundUp_twice (n : Nat) : roundUp (roundUp n) ≤ roundUp n := by
  sorry
-- #endregion

/-! ### The Kleisli category of any monad on any category -/

-- #region kleisli
instance kleisliCategory {C : Type u} [Category.{u, v} C] {T : Functor C C} (M : MonadOn T) :
    Category.{u, v} (Kl M) where
  Hom A B := A.of ⟶ T.obj B.of
  id A := M.ret A.of
  comp {_ _ X} g f := M.join X.of ⊚ (T.map g ⊚ f)
  id_comp {_ B} f := by     -- join ⊚ (map ret ⊚ f) = f
    sorry
  comp_id {A B} f := by     -- join ⊚ (map f ⊚ ret) = f
    sorry
  assoc {_ _ X D} h g f := by
    sorry
-- #endregion

end Cats.I.L10_1.Exercises
