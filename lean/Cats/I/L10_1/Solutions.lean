/-
Lecture 10.1: SOLUTIONS. Spoilers! Work in `Exercises.lean` first.
-/
import Cats.I.L10_1.Defs
namespace Cats.I.L10_1.Solutions
open Cats Cats.I.L10_1

universe u v

/-! ### Bind from the fish -/

-- #region from_fish
def bindOfFish {M : Type → Type} (F : FishMonad M) {A B : Type} (m : M A) (f : A → M B) : M B :=
  F.fish (fun m' : M A => m') f m

theorem bindOfFish_ret {M : Type → Type} (F : FishMonad M) {A B : Type} (a : A) (f : A → M B) :
    bindOfFish F (F.ret a) f = f a := by
  calc F.fish (fun m' : M A => m') f (F.ret a)
    _ = F.fish F.ret f a := (congrFun (F.fish_pre F.ret (fun m' : M A => m') f) a).symm
    _ = f a              := congrFun (F.ret_fish f) a

theorem fish_round_trip {M : Type → Type} (F : FishMonad M) {A B C : Type}
    (f : A → M B) (g : B → M C) :
    (fun a => bindOfFish F (f a) g) = F.fish f g := by
  exact (F.fish_pre f (fun m' : M B => m') g).symm
-- #endregion

/-! ### Every monad is a functor -/

-- #region functor
theorem map_id_of_bind {M : Type → Type} (B : BindMonad M) {A : Type} (m : M A) :
    B.bind m (fun a => B.ret ((fun x => x) a)) = m := by
  exact B.bind_ret m

theorem map_comp_of_bind {M : Type → Type} (B : BindMonad M) {A X Y : Type}
    (g : X → Y) (f : A → X) (m : M A) :
    B.bind (B.bind m (fun a => B.ret (f a))) (fun x => B.ret (g x))
      = B.bind m (fun a => B.ret (g (f a))) := by
  rw [B.bind_assoc]
  congr
  funext a
  rw [B.ret_bind]
-- #endregion

/-! ### Except and Logged -/

-- #region except
def exceptMonad (E : Type) : BindMonad (Except E) where
  ret a  := .ok a
  bind   := excBind
  ret_bind _ _ := by rfl
  bind_ret m := by cases m <;> rfl
  bind_assoc m _ _ := by cases m <;> rfl
-- #endregion

-- #region logged
theorem logBind_eq {A B : Type} (m : Logged A) (f : A → Logged B) :
    logBind m f = logJoin (f m.1, m.2) := by
  rfl

theorem logJoin_assoc {A : Type} (mmm : Logged (Logged (Logged A))) :
    logJoin (logJoin mmm) = logJoin (logJoin mmm.1, mmm.2) := by
  exact Prod.ext rfl String.append_assoc
-- #endregion

/-! ### State -/

-- #region state
theorem get_get {S : Type} :
    (State.bind State.get fun s₁ => State.bind State.get fun s₂ => State.ret (s₁, s₂))
      = (State.bind State.get fun s : S => State.ret (s, s)) := by
  rfl

theorem set_get {S : Type} (new : S) :
    (State.bind (State.set new) fun _ => State.get)
      = (State.bind (State.set new) fun _ => State.ret new) := by
  rfl

theorem set_set {S : Type} (x y : S) :
    (State.bind (State.set x) fun _ => State.set y) = State.set y := by
  rfl

theorem get_set {S : Type} :
    (State.bind State.get fun s : S => State.set s) = State.ret () := by
  rfl
-- #endregion

-- #region label
def labelDo {A : Type} : Tree A → State Nat (Tree Nat)
  | .leaf _ => do
    let n ← State.get
    State.set (n + 1)
    return .leaf n
  | .node l r => do
    let l' ← labelDo l
    let r' ← labelDo r
    return .node l' r'

theorem label_same {A : Type} (t : Tree A) (s : Nat) : labelDo t s = labelPlain t s := by
  induction t generalizing s with
  | leaf _ => rfl
  | node l r ihl ihr =>
    show (let (l', s₁) := labelDo l s
          let (r', s₂) := labelDo r s₁
          (Tree.node l' r', s₂)) = labelPlain (.node l r) s
    simp only [ihl, ihr, labelPlain]
-- #endregion

/-! ### Pairs -/

-- #region pair
def pairMonad : JoinMonad (fun A => A × A) where
  map f p := (f p.1, f p.2)
  map_id _ := rfl
  map_comp _ _ _ := rfl
  ret a := (a, a)
  join pp := (pp.1.1, pp.2.2)
  map_ret _ _ := rfl
  map_join _ _ := rfl
  join_ret _ := rfl
  join_map_ret _ := rfl
  join_join _ := rfl
-- #endregion

/-! ### Another monad on lists -/

-- #region strict
/-- Flatten, but give up entirely if some inner list is empty. -/
def strictJoin {A : Type} (xss : List (List A)) : List A :=
  if xss.any List.isEmpty then [] else listJoin xss

#guard strictJoin [[1, 2], [3]] == [1, 2, 3]
#guard strictJoin [[1, 2], [], [3]] == []
-- #endregion

theorem any_empty {A : Type} (xss : List (List A)) :
    xss.any List.isEmpty = true ↔ [] ∈ xss := by
  simp

/-- The two lines of the definition, as equations. -/
theorem strict_gives_up {A : Type} {xss : List (List A)} (h : [] ∈ xss) : strictJoin xss = [] := by
  unfold strictJoin; rw [ite_eq_left ((any_empty xss).2 h)]

theorem strict_joins {A : Type} {xss : List (List A)} (h : [] ∉ xss) :
    strictJoin xss = listJoin xss := by
  unfold strictJoin; rw [ite_eq_right (fun e => h ((any_empty xss).1 e))]

theorem mem_listJoin {A : Type} (x : A) (xss : List (List A)) :
    x ∈ listJoin xss ↔ ∃ xs ∈ xss, x ∈ xs := by
  induction xss with
  | nil => simp [listJoin]
  | cons xs xss ih => simp [listJoin, ih]

/-- A list that is not empty and contains nothing empty has a non-empty result. -/
theorem strict_ne_nil {A : Type} {xss : List (List A)} (h : [] ∉ xss) (ne : xss ≠ []) :
    strictJoin xss ≠ [] := by
  rw [strict_joins h]
  cases xss with
  | nil => exact absurd rfl ne
  | cons xs xss =>
    cases xs with
    | nil => simp at h
    | cons x xs => simp [listJoin]

-- #region strict_assoc
theorem strict_assoc {A : Type} (xsss : List (List (List A))) :
    strictJoin (strictJoin xsss) = strictJoin (xsss.map strictJoin) := by
  by_cases h₁ : [] ∈ xsss
  · -- some part is empty: both sides give up
    have r : [] ∈ xsss.map strictJoin := List.mem_map.2 ⟨[], h₁, rfl⟩
    rw [strict_gives_up h₁, strict_gives_up r]; rfl
  · rw [strict_joins h₁]
    by_cases h₂ : ∃ xss ∈ xsss, [] ∈ xss
    · -- some part of a part is empty: again both sides give up
      have l : [] ∈ listJoin xsss := (mem_listJoin _ _).2 h₂
      obtain ⟨xss, hx, he⟩ := h₂
      have r : [] ∈ xsss.map strictJoin := List.mem_map.2 ⟨xss, hx, strict_gives_up he⟩
      rw [strict_gives_up l, strict_gives_up r]
    · -- nothing is empty anywhere: ordinary flattening
      have none : ∀ xss ∈ xsss, [] ∉ xss := fun xss hx he => h₂ ⟨xss, hx, he⟩
      have l : [] ∉ listJoin xsss := fun e => h₂ ((mem_listJoin _ _).1 e)
      have r : [] ∉ xsss.map strictJoin := by
        intro e
        obtain ⟨xss, hx, he⟩ := List.mem_map.1 e
        exact strict_ne_nil (none xss hx) (fun e => h₁ (e ▸ hx)) he
      have same : xsss.map strictJoin = xsss.map listJoin :=
        List.map_congr_left fun xss hx => strict_joins (none xss hx)
      rw [strict_joins l, strict_joins r, same]
      exact listMonad.join_join xsss
-- #endregion

theorem strict_join_ret {A : Type} (xs : List A) : strictJoin [xs] = xs := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    rw [strict_joins (by simp)]
    exact listMonad.join_ret (x :: xs)

theorem strict_join_map_ret {A : Type} (xs : List A) : strictJoin (xs.map fun a => [a]) = xs := by
  rw [strict_joins (by simp)]
  exact listMonad.join_map_ret xs

theorem strict_map {A B : Type} (f : A → B) (xss : List (List A)) :
    (strictJoin xss).map f = strictJoin (xss.map (List.map f)) := by
  by_cases h : [] ∈ xss
  · rw [strict_gives_up h, strict_gives_up (List.mem_map.2 ⟨[], h, rfl⟩)]; rfl
  · rw [strict_joins h, strict_joins (by simpa using h)]
    exact listMonad.map_join f xss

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
  calc x = m (e x) := (undo x).symm
    _ = m (e y)    := by rw [same]
    _ = y          := undo y

theorem const_bool_no_monad (M : MonadOn (constF Bool)) : False := by
  have h := const_no_monad M true false
  contradiction
-- #endregion

/-! ### Continuations -/

-- #region cont
def contMonad (R : Type) : BindMonad (Cont R) where
  ret a := fun k => k a
  bind m f := fun k => m (fun a => f a k)
  ret_bind _ _ := by rfl
  bind_ret _ := by rfl
  bind_assoc _ _ _ := by rfl
-- #endregion

/-! ### A monad on an order -/

-- #region order
theorem roundUp_mono {m n : Nat} (h : m ≤ n) : roundUp m ≤ roundUp n := by
  unfold roundUp; omega

theorem le_roundUp (n : Nat) : n ≤ roundUp n := by
  unfold roundUp; omega

theorem roundUp_twice (n : Nat) : roundUp (roundUp n) ≤ roundUp n := by
  unfold roundUp; omega

def roundUpF : Functor Up Up where
  obj n := ⟨roundUp n.val⟩
  map f := ⟨roundUp_mono f.down⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The laws are `rfl`: in an order, two arrows with the same ends are equal. -/
def roundUpMonad : MonadOn roundUpF where
  η := { app n := ⟨le_roundUp n.val⟩, naturality _ := rfl }
  μ := { app n := ⟨roundUp_twice n.val⟩, naturality _ := rfl }
  left_unit _ := rfl
  right_unit _ := rfl
  assoc _ := rfl
-- #endregion

/-! ### The Kleisli category of any monad on any category -/

-- #region kleisli
instance kleisliCategory {C : Type u} [Category.{u, v} C] {T : Functor C C} (M : MonadOn T) :
    Category.{u, v} (Kl M) where
  Hom A B := A.of ⟶ T.obj B.of
  id A := M.ret A.of
  comp {_ _ X} g f := M.join X.of ⊚ (T.map g ⊚ f)
  id_comp {_ B} f := by
    calc M.join B.of ⊚ (T.map (M.ret B.of) ⊚ f)
      _ = (M.join B.of ⊚ T.map (M.ret B.of)) ⊚ f := by rw [Category.assoc]
      _ = 𝟙 (T.obj B.of) ⊚ f                     := by rw [M.join_map_ret]
      _ = f                                        := by rw [Category.id_comp]
  comp_id {A B} f := by
    calc M.join B.of ⊚ (T.map f ⊚ M.ret A.of)
      _ = M.join B.of ⊚ (M.ret (T.obj B.of) ⊚ f) := by rw [M.ret_nat]
      _ = (M.join B.of ⊚ M.ret (T.obj B.of)) ⊚ f := by rw [Category.assoc]
      _ = 𝟙 (T.obj B.of) ⊚ f                     := by rw [M.join_ret]
      _ = f                                        := by rw [Category.id_comp]
  assoc {_ _ X D} h g f := by
    calc M.join D.of ⊚ (T.map (M.join D.of ⊚ (T.map h ⊚ g)) ⊚ f)
      -- T preserves composition
      _ = (M.join D.of ⊚ T.map (M.join D.of)) ⊚ (T.map (T.map h) ⊚ (T.map g ⊚ f)) := by
          simp only [Functor.map_comp, Category.assoc]
      -- the square law
      _ = (M.join D.of ⊚ M.join (T.obj D.of)) ⊚ (T.map (T.map h) ⊚ (T.map g ⊚ f)) := by
          rw [M.join_join]
      -- naturality of μ
      _ = M.join D.of ⊚ ((T.map h ⊚ M.join X.of) ⊚ (T.map g ⊚ f)) := by
          rw [M.join_nat]; simp only [Category.assoc]
      _ = M.join D.of ⊚ (T.map h ⊚ (M.join X.of ⊚ (T.map g ⊚ f))) := by
          simp only [Category.assoc]
-- #endregion

end Cats.I.L10_1.Solutions
