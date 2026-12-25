/-
Lecture II 3.2: SOLUTIONS. Spoilers! Work in `Exercises.lean` first.
-/
import Cats.II.L3_2.Defs
namespace Cats.II.L3_2.Solutions
open Cats Cats.I.L2_1 Cats.II.L3_2

-- #region surj_unit
theorem surj_unit {M N : Mon} (h : M.Carrier → N.Carrier)
    (mul : ∀ a b, h (M.mul a b) = N.mul (h a) (h b))
    (surj : ∀ n, ∃ m, h m = n) : h M.one = N.one := by
  obtain ⟨m, hm⟩ := surj N.one
  calc h M.one
    _ = N.mul N.one (h M.one) := (N.one_mul _).symm
    _ = N.mul (h m) (h M.one) := by rw [hm]
    _ = h (M.mul m M.one) := (mul _ _).symm
    _ = h m := by rw [M.mul_one]
    _ = N.one := hm
-- #endregion

-- #region reflects_iso
theorem reflects_iso {M N : Mon} (h : M ⟶ N) (g : N.Carrier → M.Carrier)
    (gh : ∀ a, g (h.toFun a) = a) (hg : ∀ b, h.toFun (g b) = b) : IsIso h := by
  let k : N ⟶ M :=
    { toFun := g
      map_one := by rw [← h.map_one, gh]
      map_mul := fun a b => by
        calc g (N.mul a b)
          _ = g (N.mul (h.toFun (g a)) (h.toFun (g b))) := by rw [hg, hg]
          _ = g (h.toFun (M.mul (g a) (g b))) := by rw [h.map_mul]
          _ = M.mul (g a) (g b) := gh _ }
  exact ⟨k, MonHom.ext (funext gh), MonHom.ext (funext hg)⟩
-- #endregion

-- #region nat_free
/-- `m · m · … · m`, with `n` factors. -/
def pow (N : Mon) (m : N.Carrier) : Nat → N.Carrier
  | 0     => N.one
  | n + 1 => N.mul (pow N m n) m

theorem pow_add (N : Mon) (m : N.Carrier) (a b : Nat) :
    pow N m (a + b) = N.mul (pow N m a) (pow N m b) := by
  induction b with
  | zero => exact (N.mul_one _).symm
  | succ b ih =>
    calc pow N m (a + (b + 1))
      _ = N.mul (pow N m (a + b)) m := rfl
      _ = N.mul (N.mul (pow N m a) (pow N m b)) m := by rw [ih]
      _ = N.mul (pow N m a) (N.mul (pow N m b) m) := N.mul_assoc _ _ _

theorem nat_free : IsFree natAdd (fun (_ : Unit) => (1 : Nat)) where
  factor N q := ⟨⟨pow N (q ()), rfl, pow_add N (q ())⟩, by
    funext x
    exact N.one_mul (q ())⟩
  unique N g h same := by
    apply MonHom.ext
    funext n
    induction n with
    | zero => exact g.map_one.trans h.map_one.symm
    | succ n ih =>
      calc g.toFun (natAdd.mul n (1 : Nat))
        _ = N.mul (g.toFun n) (g.toFun (1 : Nat)) := g.map_mul n (1 : Nat)
        _ = N.mul (h.toFun n) (g.toFun (1 : Nat)) := congrArg (N.mul · _) ih
        _ = N.mul (h.toFun n) (h.toFun (1 : Nat)) := congrArg (N.mul _ ·) (congrFun same ())
        _ = h.toFun (natAdd.mul n (1 : Nat)) := (h.map_mul n (1 : Nat)).symm
-- #endregion

-- #region generators_apart
theorem generators_apart {X : Type} [DecidableEq X] {F : Mon} {p : X ⟶ U.obj F}
    (free : IsFree F p) {x y : X} (same : p x = p y) : x = y := by
  obtain ⟨h, hq⟩ := free.factor boolOr (fun z => decide (z = y))
  have hx : h.toFun (p x) = decide (x = y) := congrFun hq x
  have hy : h.toFun (p y) = decide (y = y) := congrFun hq y
  rw [same, hy] at hx
  exact of_decide_eq_true (hx.symm.trans (decide_eq_true rfl))
-- #endregion

-- #region fusion
theorem fusion {X : Type} {M N : Mon} (h : M ⟶ N) (q : X → M.Carrier) :
    h ⊚ foldHom M q = foldHom N (fun x => h.toFun (q x)) := by
  apply (lists_free X).unique
  funext x
  show h.toFun (M.mul (q x) M.one) = N.mul (h.toFun (q x)) N.one
  rw [M.mul_one, N.mul_one]
-- #endregion

-- #region free_functor
/-- What a function on generators does to lists. -/
def freeMap {X Y : Type} (f : X → Y) : lists X ⟶ lists Y :=
  foldHom (lists Y) (fun x => [f x])

theorem freeMap_id (X : Type) : freeMap (fun x : X => x) = 𝟙 (lists X) := by
  apply (lists_free X).unique
  funext x
  rfl

theorem freeMap_comp {X Y Z : Type} (g : Y → Z) (f : X → Y) :
    freeMap (fun x => g (f x)) = freeMap g ⊚ freeMap f := by
  apply (lists_free X).unique
  funext x
  rfl

/-- The free monoid functor, from sets to monoids. -/
def Free : Functor Type Mon where
  obj := lists
  map := freeMap
  map_id := freeMap_id
  map_comp := freeMap_comp

/-- On lists it is the ordinary `map`. -/
theorem freeMap_is_map {X Y : Type} (f : X → Y) (xs : List X) :
    (freeMap f).toFun xs = xs.map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (f x :: ·) ih
-- #endregion

-- #region free_iso
theorem free_iso {X : Type} {F G : Mon} {p : X ⟶ U.obj F} {q : X ⟶ U.obj G}
    (hF : IsFree F p) (hG : IsFree G q) :
    ∃ i : F ⟶ G, IsIso i ∧ U.map i ⊚ p = q := by
  obtain ⟨i, hi⟩ := hF.factor G q
  obtain ⟨j, hj⟩ := hG.factor F p
  refine ⟨i, ⟨j, ?_, ?_⟩, hi⟩
  · apply hF.unique
    calc U.map (j ⊚ i) ⊚ p
      _ = U.map j ⊚ (U.map i ⊚ p) := rfl
      _ = p := by rw [hi, hj]
  · apply hG.unique
    calc U.map (i ⊚ j) ⊚ q
      _ = U.map i ⊚ (U.map j ⊚ q) := rfl
      _ = q := by rw [hj, hi]
-- #endregion

-- #region no_section
/-- Suppose every non-empty type had a chosen element, and every function respected the choice. -/
theorem no_section (e : (X : Type) → [Nonempty X] → X)
    (respects : ∀ {X Y : Type} [Nonempty X] [Nonempty Y] (f : X → Y), f (e X) = e Y) :
    False := by
  have h : (!(e Bool)) = e Bool := respects (fun b : Bool => !b)
  cases hb : e Bool <;> simp [hb] at h
-- #endregion

-- #region quot_iso
/-- A surjective homomorphism shows its target as a quotient of its source. -/
theorem quot_iso {M N : Mon} (h : M ⟶ N) (surj : ∀ n, ∃ m, h.toFun m = n) :
    ∃ i : (kernel h).quot ⟶ N, IsIso i := by
  let s : Setoid M.Carrier := ⟨(kernel h).rel, (kernel h).equiv⟩
  let i : (kernel h).quot ⟶ N :=
    { toFun := Quotient.lift (s := s) h.toFun (fun _ _ same => same)
      map_one := h.map_one
      map_mul := fun a b => Quotient.inductionOn₂ a b fun a b => h.map_mul a b }
  refine ⟨i, reflects_iso i (fun n => Quotient.mk s (Classical.choose (surj n))) ?_ ?_⟩
  · intro a
    exact Quotient.inductionOn a fun a => Quotient.sound (Classical.choose_spec (surj (h.toFun a)))
  · intro n
    exact Classical.choose_spec (surj n)

/-- Every monoid is a quotient of a free one, up to isomorphism. -/
theorem every_monoid (M : Mon) : ∃ i : (kernel (eval M)).quot ⟶ M, IsIso i :=
  quot_iso (eval M) fun m => ⟨[m], eval_surjective M m⟩
-- #endregion

-- #region machine
/-- All functions from `S` to itself, with composition: `f · g` is "first `g`, then `f`". -/
def endo (S : Type) : Mon :=
  ⟨S → S, fun f g s => f (g s), fun s => s, fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩

inductive Key where | push | coin

/-- A turnstile. `true` means unlocked. -/
def press : Key → (Bool → Bool)
  | .coin => fun _ => true
  | .push => fun _ => false

/-- The rightmost key acts first. -/
example : fold (endo Bool) press [.push, .coin] false = false := rfl
example : fold (endo Bool) press [.coin, .push] false = true := rfl

theorem run_split {S X : Type} (step : X → S → S) (xs ys : List X) (s : S) :
    fold (endo S) step (xs ++ ys) s = fold (endo S) step xs (fold (endo S) step ys s) :=
  congrFun (fold_append (endo S) step xs ys) s
-- #endregion

end Cats.II.L3_2.Solutions
