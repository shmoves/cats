/-
Lecture 6.2: SOLUTIONS. Spoilers! Work in `Exercises.lean` first.
-/
import Cats.I.L6_2.Defs
namespace Cats.I.L6_2.Solutions
open Cats Cats.I.L6_2

universe u v

-- #region fun_eq
theorem fun_eq : (fun b : Bool => if b then false else true) = not := by
  funext b
  cases b <;> rfl

theorem fun_ne : (fun n : Nat => n * n) ≠ (fun n => n + n) := by
  intro h
  have h1 : 1 * 1 = 1 + 1 := congrFun h 1   -- both functions, applied to 1
  contradiction                             -- 1 = 2 is false
-- #endregion

-- #region mapOption_comp
theorem mapOption_comp {A B C : Type} (g : B → C) (f : A → B) (m : Option A) :
    mapOption (g ∘ f) m = (mapOption g ∘ mapOption f) m := by
  cases m with
  | none =>
    calc mapOption (g ∘ f) none
      _ = none                             := by rw [mapOption_none]
      _ = mapOption g none                 := by rw [mapOption_none]
      _ = mapOption g (mapOption f none)   := by rw [mapOption_none f]
      _ = (mapOption g ∘ mapOption f) none := by rw [Function.comp_apply]
  | some x =>
    calc mapOption (g ∘ f) (some x)
      _ = some ((g ∘ f) x)                     := by rw [mapOption_some]
      _ = some (g (f x))                       := by rw [Function.comp_apply]
      _ = mapOption g (some (f x))             := by rw [mapOption_some]
      _ = mapOption g (mapOption f (some x))   := by rw [mapOption_some f]
      _ = (mapOption g ∘ mapOption f) (some x) := by rw [Function.comp_apply]
-- #endregion

-- #region free_comp
theorem free_comp {F : Type → Type} (fmap : {A B : Type} → (A → B) → F A → F B)
    (fmap_id : ∀ A : Type, fmap (id : A → A) = id)
    -- extending a relation to containers, and fact (E)
    (Lift : {A A' : Type} → (A → A' → Prop) → (F A → F A' → Prop))
    (lift_eq : ∀ {A : Type} (m m' : F A), Lift Eq m m' ↔ m = m')
    -- fact (P)
    (param : ∀ {A A' B B' : Type} (R : A → A' → Prop) (S : B → B' → Prop)
      (u : A → B) (v : A' → B'), (∀ a a', R a a' → S (u a) (v a')) →
      ∀ m m', Lift R m m' → Lift S (fmap u m) (fmap v m'))
    {A B C : Type} (g : B → C) (f : A → B) :
    fmap (g ∘ f) = fmap g ∘ fmap f := by
  have part2 : ∀ m m', Lift (fun b c => g b = c) m m' → fmap g m = m' := by
    intro m m' h
    have k : fmap g m = fmap id m' :=
      (lift_eq _ _).mp (param (fun b c => g b = c) Eq g id (fun _ _ e => e) m m' h)
    rw [k, fmap_id]
    rfl
  funext m
  have start : Lift Eq m m := (lift_eq m m).mpr rfl
  have related : Lift (fun b c => g b = c) (fmap f m) (fmap (g ∘ f) m) :=
    param Eq (fun b c => g b = c) f (g ∘ f) (fun _ _ e => congrArg (g ∘ f) e) m m start
  exact (part2 _ _ related).symm
-- #endregion

-- #region spyMap_laws
theorem spyMap_id {A : Type} (m : Option A) : spyMap id m = m := by
  unfold spyMap
  rw [ite_eq_left rfl]
  exact mapOption_id m

theorem bool_ne_unit : Bool ≠ Unit := by
  intro h
  have all_equal : ∀ x y : Bool, x = y := by
    rw [h]
    exact fun _ _ => rfl
  exact Bool.noConfusion (all_equal true false)

theorem spyMap_not_comp :
    ¬ ∀ (A B C : Type) (g : B → C) (f : A → B), spyMap (g ∘ f) = spyMap g ∘ spyMap f := by
  intro h
  -- go from Bool to Unit and back
  have h1 := congrFun (h Bool Unit Bool (fun _ => true) (fun _ => ())) (some true)
  unfold spyMap at h1
  rw [ite_eq_left rfl, ite_eq_right bool_ne_unit, ite_eq_right bool_ne_unit.symm] at h1
  have h2 : some true = none := h1   -- what is left of the claimed law
  contradiction
-- #endregion

-- #region mapList_comp
theorem mapList_comp {A B C : Type} (g : B → C) (f : A → B) (xs : List A) :
    mapList (g ∘ f) xs = mapList g (mapList f xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    calc mapList (g ∘ f) (x :: xs)
      _ = (g ∘ f) x :: mapList (g ∘ f) xs    := by rw [mapList_cons]
      _ = g (f x) :: mapList (g ∘ f) xs      := by rw [Function.comp_apply]
      _ = g (f x) :: mapList g (mapList f xs) := by rw [ih]
      _ = mapList g (f x :: mapList f xs)    := by rw [mapList_cons]
      _ = mapList g (mapList f (x :: xs))    := by rw [mapList_cons f]

/-- Both laws together: `List` is a functor. -/
def listFunctor : Functor Type Type where
  obj := List
  map := mapList
  map_id _     := funext mapList_id
  map_comp g f := funext (mapList_comp g f)
-- #endregion

-- #region length_map
theorem length_map {A B : Type} (f : A → B) (xs : List A) :
    (mapList f xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [mapList_cons, List.length_cons, List.length_cons, ih]
-- #endregion

-- #region tree
def mapTree {A B : Type} (f : A → B) : Tree A → Tree B
  | .leaf       => .leaf
  | .node l x r => .node (mapTree f l) (f x) (mapTree f r)

theorem mapTree_id {A : Type} (t : Tree A) : mapTree id t = t := by
  induction t with
  | leaf => rfl
  | node l x r ihl ihr =>        -- one hypothesis per smaller tree
    rw [mapTree, ihl, ihr, id_def]

instance : Mappable Tree where
  fmap := mapTree
-- #endregion

-- #region post
theorem post_id {Obj : Type u} [Category.{u, v} Obj] {R A : Obj} (g : R ⟶ A) :
    𝟙 A ⊚ g = g :=
  Category.id_comp g

theorem post_comp {Obj : Type u} [Category.{u, v} Obj] {R A B C : Obj}
    (h : B ⟶ C) (f : A ⟶ B) (g : R ⟶ A) :
    (h ⊚ f) ⊚ g = h ⊚ (f ⊚ g) :=
  Category.assoc h f g
-- #endregion

-- #region contramap
def contramap {A B : Type} (f : B → A) (p : A → Bool) : B → Bool :=
  fun b => p (f b)
-- #endregion

-- #region pair
def toPair {A : Type} (g : Bool → A) : A × A := (g true, g false)
def ofPair {A : Type} (p : A × A) : Bool → A := fun b => if b then p.1 else p.2

theorem ofPair_toPair {A : Type} (g : Bool → A) : ofPair (toPair g) = g := by
  funext b
  cases b <;> rfl

theorem toPair_ofPair {A : Type} (p : A × A) : toPair (ofPair p) = p := rfl

/-- Mapping before or after the translation makes no difference. -/
theorem toPair_map {A B : Type} (f : A → B) (g : Bool → A) :
    toPair (f ∘ g) = (f (toPair g).1, f (toPair g).2) := rfl
-- #endregion

-- #region no_extract
theorem no_extract (extract : (A : Type) → Option A → A) : False :=
  (extract Empty none).elim

theorem no_extract_reader (extract : (R A : Type) → Reader R A → A) : False :=
  (extract Empty Empty id).elim
-- #endregion

-- #region ask
/-- A functor that asks questions about an `A` it never shows. -/
def Ask (A : Type) : Type := (A → Bool) → Bool

def mapAsk {A B : Type} (f : A → B) (k : Ask A) : Ask B :=
  fun p => k (fun a => p (f a))

def askFunctor : Functor Type Type where
  obj := Ask
  map := mapAsk
  map_id _     := rfl
  map_comp _ _ := rfl
-- #endregion

end Cats.I.L6_2.Solutions
