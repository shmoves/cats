/-
Lecture III 5.1: Eilenberg-Moore and Lawvere. Definitions used by the chapter and the exercises.
`emAdj`, `freeT`, `forgetT` are from III 4.2, `monadOf` is from II 6.2, `Kl` and the monads are from
I 10.1, the functor `monF` of the operations of a monoid is from II 8.1, `Mon` is from II 3.2.
-/
import Cats.III.L4_2.Defs
import Cats.II.L6_2.Defs
import Cats.II.L8_1.Defs
namespace Cats.III.L5_1
open Cats
open Cats.I.L10_1 (MonadOn Kl listJoin)
open Cats.II.L3_2 (Mon MonHom natAdd natMul)
open Cats.II.L5_2 (eta eps eps_natural triangle_L triangle_R)
open Cats.II.L6_2 (monadOf)
open Cats.II.L8_1 (MonF)
open Cats.II.L9_2 (IsAlgebra listM)
open Cats.III.L4_2 (freeAlg freeT forgetT evalT emAdj)

universe u v u₁ v₁ u₂ v₂

/-! ## Once around: from the monad to its algebras and back -/

section
variable {C : Type u} [Category.{u, v} C] {T : Functor C C}

-- #region round-trip
/-- Up and down again: on objects and on arrows this is the functor we started with. -/
example (m : MonadOn T) (a : C) : (forgetT m).obj ((freeT m).obj a) = T.obj a := rfl
example (m : MonadOn T) {a b : C} (f : a ⟶ b) : (forgetT m).map ((freeT m).map f) = T.map f := rfl

/-- The unit and the multiplication of the monad of this adjunction are the given ones. -/
example (m : MonadOn T) (a : C) : (monadOf (emAdj m)).η.app a = m.η.app a := rfl
example (m : MonadOn T) (a : C) : (monadOf (emAdj m)).μ.app a = m.μ.app a := rfl

/-- All in one line: monad, adjunction, monad, and nothing has changed. -/
theorem round_trip (m : MonadOn T) : (monadOf (emAdj m) : MonadOn T) = m := rfl
-- #endregion

/-! ## The Kleisli category and its adjunction -/

-- #region kleisli-category
/-- The Kleisli category. An arrow from `a` to `b` is an arrow `a ⟶ T b` of `C`. -/
instance klCategory (m : MonadOn T) : Category.{u, v} (Kl m) where
  Hom a b := a.of ⟶ T.obj b.of
  id a := m.ret a.of                                        -- the identity is η
  comp {_ _ c} g f := m.join c.of ⊚ (T.map g ⊚ f)           -- the fish: f, then g inside, then μ
  id_comp f := by rw [← Category.assoc, m.join_map_ret, Category.id_comp]
  comp_id f := by rw [m.ret_nat, ← Category.assoc, m.join_ret, Category.id_comp]
  assoc h g f := by
    simp only [Functor.map_comp, Category.assoc]
    rw [← Category.assoc (m.join _) (T.map (m.join _)), ← m.join_join]
    simp only [Category.assoc]
    rw [← Category.assoc (m.join _) (T.map (T.map h)), ← m.join_nat]
    simp only [Category.assoc]
-- #endregion

-- #region kl-free
/-- An ordinary arrow, seen as a program that adds no effect. -/
def pureArrow (m : MonadOn T) {a b : C} (f : a ⟶ b) : a ⟶ T.obj b := m.ret b ⊚ f

/-- `F_T`: objects stay as they are, and `f` becomes a program without effect. -/
def klFree (m : MonadOn T) : Functor C (Kl m) where
  obj a := ⟨a⟩
  map f := pureArrow m f
  map_id a := Category.comp_id (m.ret a)
  map_comp {a b c} g f := by
    show m.ret c ⊚ (g ⊚ f) = m.join c ⊚ (T.map (m.ret c ⊚ g) ⊚ (m.ret b ⊚ f))
    rw [T.map_comp, Category.assoc, ← Category.assoc (m.join c), m.join_map_ret, Category.id_comp,
      ← Category.assoc (T.map g), m.ret_nat, Category.assoc]
-- #endregion

-- #region kl-forget
/-- `U_T`: the object `b` becomes `T b`, and a program `a ⟶ T b` is extended to all of `T a`. -/
def klForget (m : MonadOn T) : Functor (Kl m) C where
  obj a := T.obj a.of
  map {_ b} f := m.join b.of ⊚ T.map f                      -- `bind`, with its arguments swapped
  map_id a := m.join_map_ret a.of
  map_comp {a b c} g f := by
    show m.join c.of ⊚ T.map (m.join c.of ⊚ (T.map g ⊚ f))
       = (m.join c.of ⊚ T.map g) ⊚ (m.join b.of ⊚ T.map f)
    simp only [Functor.map_comp, Category.assoc]
    rw [← Category.assoc (m.join _) (T.map (m.join _)), ← m.join_join, Category.assoc,
      ← Category.assoc (m.join _) (T.map (T.map g)), ← m.join_nat, Category.assoc]
-- #endregion

-- #region kl-adj
/-- The counit is a program from `T b` to `b`. As an arrow of `C` it is the identity on `T b`. -/
def klCounit (m : MonadOn T) (b : Kl m) : (⟨T.obj b.of⟩ : Kl m) ⟶ b := 𝟙 (T.obj b.of)

def klAdj (m : MonadOn T) : Adjunction (klFree m) (klForget m) where
  unit   := { app := m.η.app
              naturality := fun {a b} f => by
                show (m.join b ⊚ T.map (m.ret b ⊚ f)) ⊚ m.ret a = m.ret b ⊚ f
                rw [T.map_comp, ← Category.assoc, m.join_map_ret, Category.id_comp, m.ret_nat] }
  counit := { app := klCounit m
              naturality := fun {a b} f => by
                show m.join b.of ⊚ (T.map f ⊚ 𝟙 (T.obj a.of))
                   = m.join b.of ⊚ (T.map (𝟙 (T.obj b.of)) ⊚ (m.ret (T.obj b.of) ⊚ (m.join b.of ⊚ T.map f)))
                rw [Category.comp_id, T.map_id, Category.id_comp, ← Category.assoc (m.join b.of),
                  m.join_ret, Category.id_comp] }
  triangle_left a := by
    show m.join a ⊚ (T.map (𝟙 (T.obj a)) ⊚ (m.ret (T.obj a) ⊚ m.ret a)) = m.ret a
    rw [T.map_id, Category.id_comp, ← Category.assoc, m.join_ret, Category.id_comp]
  triangle_right b := by
    show (m.join b.of ⊚ T.map (𝟙 (T.obj b.of))) ⊚ m.ret (T.obj b.of) = 𝟙 (T.obj b.of)
    rw [T.map_id, Category.comp_id, m.join_ret]
-- #endregion

-- #region kl-round-trip
/-- Two functors with the same action on objects are equal if they agree on all arrows. -/
theorem functor_ext {C : Type u₁} [Category.{u₁, v₁} C] {D : Type u₂} [Category.{u₂, v₂} D]
    {obj : C → D} {map map' : {a b : C} → (a ⟶ b) → (obj a ⟶ obj b)} {i c i' c'}
    (h : ∀ {a b : C} (f : a ⟶ b), map f = map' f) :
    (⟨obj, map, i, c⟩ : Functor C D) = ⟨obj, map', i', c'⟩ := by
  have e : @map = @map' := by funext a b f; exact h f
  cases e; rfl

/-- On arrows, the round trip needs a proof: μ ∘ T (η ∘ f) = T f. -/
theorem kl_round_map (m : MonadOn T) {a b : C} (f : a ⟶ b) :
    (klForget m).map ((klFree m).map f) = T.map f := by
  show m.join b ⊚ T.map (m.ret b ⊚ f) = T.map f
  rw [T.map_comp, ← Category.assoc, m.join_map_ret, Category.id_comp]

theorem kl_round_functor (m : MonadOn T) : (klForget m).comp (klFree m) = T :=
  functor_ext (fun f => kl_round_map m f)

/-- Unit and multiplication are again the given ones. -/
example (m : MonadOn T) (a : C) : (monadOf (klAdj m)).η.app a = m.η.app a := rfl
theorem kl_round_mult (m : MonadOn T) (a : C) : (monadOf (klAdj m)).μ.app a = m.μ.app a := by
  show m.join a ⊚ T.map (𝟙 (T.obj a)) = m.join a
  rw [T.map_id, Category.comp_id]
-- #endregion
end

/-! ## First and last: the comparison functors -/

section
variable {C : Type u₁} [Category.{u₁, v₁} C] {D : Type u₂} [Category.{u₂, v₂} D]
  {L : Functor C D} {R : Functor D C}

-- #region from-kleisli
/-- From the Kleisli category into any adjunction for the same monad: `K a = L a`, and a program
`f : a ⟶ R L b` becomes its translation `ε ∘ L f : L a ⟶ L b`. -/
def fromKl (adj : Adjunction L R) : Functor (Kl (monadOf adj)) D where
  obj a := L.obj a.of
  map {_ b} f := eps adj (L.obj b.of) ⊚ L.map f
  map_id a := triangle_L adj a.of
  map_comp {a b c} g f := by
    let e := eps adj (L.obj c.of)
    let g' : b.of ⟶ R.obj (L.obj c.of) := g
    let f' : a.of ⟶ R.obj (L.obj b.of) := f
    calc e ⊚ L.map (R.map e ⊚ (R.map (L.map g') ⊚ f'))
      _ = (e ⊚ L.map (R.map (e ⊚ L.map g'))) ⊚ L.map f' := by
            rw [← Category.assoc (R.map e), ← R.map_comp, L.map_comp, ← Category.assoc]
      _ = ((e ⊚ L.map g') ⊚ eps adj (L.obj b.of)) ⊚ L.map f' := by rw [eps_natural adj (e ⊚ L.map g')]
      _ = (e ⊚ L.map g') ⊚ (eps adj (L.obj b.of) ⊚ L.map f') := Category.assoc _ _ _

/-- The first triangle: `K ∘ F_T = L`. -/
theorem fromKl_free (adj : Adjunction L R) : (fromKl adj).comp (klFree (monadOf adj)) = L :=
  functor_ext (fun {a b} f => by
    show eps adj (L.obj b) ⊚ L.map (eta adj b ⊚ f) = L.map f
    rw [L.map_comp, ← Category.assoc, triangle_L, Category.id_comp])

/-- The second triangle: `R ∘ K = U_T`. -/
theorem fromKl_forget (adj : Adjunction L R) : R.comp (fromKl adj) = klForget (monadOf adj) :=
  functor_ext (fun {_ b} f => R.map_comp (eps adj (L.obj b.of)) (L.map f))
-- #endregion

/-- Equal functors do the same with every arrow. (`HEq`: the two sides have types that are equal,
but not by computation.) -/
theorem map_heq {F G : Functor C D} (e : F = G) {a b : C} (f : a ⟶ b) : HEq (F.map f) (G.map f) := by
  cases e; rfl

/-- An arrow out of `L a` is known from its translation. -/
theorem from_translation (adj : Adjunction L R) {a : C} {d : D} (h : L.obj a ⟶ d) :
    h = eps adj d ⊚ L.map (R.map h ⊚ eta adj a) := by
  rw [L.map_comp, ← Category.assoc, ← eps_natural adj h, Category.assoc, triangle_L, Category.comp_id]

-- #region from-kleisli-unique
/-- There is no other choice: whatever satisfies the two conditions is `fromKl adj`. -/
theorem fromKl_unique (adj : Adjunction L R) (K : Functor (Kl (monadOf adj)) D)
    (up : K.comp (klFree (monadOf adj)) = L) (down : R.comp K = klForget (monadOf adj)) :
    K = fromKl adj
-- #endregion
  := by
  obtain ⟨obj, map, i, c⟩ := K
  have o : obj = fun a => L.obj a.of := funext fun a => congrFun (congrArg Functor.obj up) a.of
  subst o
  refine functor_ext (map' := (fromKl adj).map) fun {a b} f => ?_
  have h : R.map (map f) = (klForget (monadOf adj)).map f := eq_of_heq (map_heq down f)
  refine (from_translation adj (map f)).trans ?_
  rw [h]
  refine congrArg (fun k => eps adj (L.obj b.of) ⊚ L.map k) ?_
  show ((monadOf adj).join b.of ⊚ R.map (L.map f)) ⊚ (monadOf adj).ret a.of = f
  exact (Category.assoc _ _ _).trans ((congrArg _ ((monadOf adj).ret_nat f)).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ⊚ _) ((monadOf adj).join_ret b.of)).trans (Category.id_comp _))))

-- #region to-em
/-- From any adjunction into the algebras of its monad: `d` becomes the algebra `(R d, R ε)`. -/
def toEM (adj : Adjunction L R) : Functor D (EM (monadOf adj)) where
  obj d :=
    { alg  := ⟨R.obj d, R.map (eps adj d)⟩
      laws :=
        { unit := triangle_R adj d                          -- first law: the snake of `R`
          mult := by                                        -- second law: ε is natural at ε
            show R.map (eps adj d) ⊚ R.map (eps adj (L.obj (R.obj d)))
               = R.map (eps adj d) ⊚ R.map (L.map (R.map (eps adj d)))
            rw [← R.map_comp, ← R.map_comp, eps_natural adj (eps adj d)] } }
  map {d d'} h := ⟨R.map h, by                              -- an arrow of algebras: ε is natural at h
    show R.map h ⊚ R.map (eps adj d) = R.map (eps adj d') ⊚ R.map (L.map (R.map h))
    rw [← R.map_comp, ← R.map_comp, eps_natural adj h]⟩
  map_id d := Algebra.Hom.ext (R.map_id d)
  map_comp g f := Algebra.Hom.ext (R.map_comp g f)

/-- Both triangles: `Uᵀ ∘ K = R`, and `K ∘ L = Fᵀ`. -/
example (adj : Adjunction L R) : (forgetT (monadOf adj)).comp (toEM adj) = R := rfl
example (adj : Adjunction L R) : (toEM adj).comp L = freeT (monadOf adj) := rfl
-- #endregion

-- #region to-em-unique
/-- And here: whatever satisfies the two conditions is `toEM adj`. -/
theorem toEM_unique (adj : Adjunction L R) (K : Functor D (EM (monadOf adj)))
    (down : (forgetT (monadOf adj)).comp K = R) (up : K.comp L = freeT (monadOf adj)) :
    K = toEM adj
-- #endregion
  := by
  obtain ⟨obj, map, i, c⟩ := K
  obtain ⟨car, σ, l, rfl⟩ : ∃ (car : D → C) (σ : ∀ d, R.obj (L.obj (car d)) ⟶ car d)
      (l : ∀ d, _), obj = fun d => ⟨⟨car d, σ d⟩, l d⟩ :=
    ⟨fun d => (obj d).alg.carrier, fun d => (obj d).alg.act, fun d => (obj d).laws, rfl⟩
  have o : car = R.obj := congrArg Functor.obj down
  subst o
  have arrows : ∀ {d d' : D} (h : d ⟶ d'), (map h).arrow = R.map h := fun h => eq_of_heq (map_heq down h)
  have free : ∀ a, σ (L.obj a) = R.map (eps adj (L.obj a)) := fun a => by
    have e := congrFun (congrArg Functor.obj up) a
    injection e with e; injection e with _ e
  have s : σ = fun d => R.map (eps adj d) := funext fun d => by
    have square := (map (eps adj d)).comm
    rw [arrows] at square
    have square : R.map (eps adj d) ⊚ σ (L.obj (R.obj d)) = σ d ⊚ R.map (L.map (R.map (eps adj d))) := square
    rw [free, ← R.map_comp, eps_natural adj (eps adj d), R.map_comp] at square
    have undo : R.map (L.map (R.map (eps adj d))) ⊚ R.map (L.map (eta adj (R.obj d))) = 𝟙 _ := by
      rw [← R.map_comp, ← L.map_comp, triangle_R, L.map_id, R.map_id]
    have both := congrArg (· ⊚ R.map (L.map (eta adj (R.obj d)))) square
    simp only [Category.assoc, undo, Category.comp_id] at both
    exact both.symm
  subst s
  exact functor_ext (map' := (toEM adj).map) fun h => Algebra.Hom.ext (arrows h)
end

section
variable {C : Type u} [Category.{u, v} C] {T : Functor C C}

-- #region comparison
/-- Straight from programs to algebras: `a` becomes the free algebra on `a`. -/
def compareT (m : MonadOn T) : Functor (Kl m) (EM m) := fromKl (emAdj m)

example (m : MonadOn T) (a : C) : (compareT m).obj ⟨a⟩ = freeAlg m a := rfl
example (m : MonadOn T) {a b : Kl m} (f : a ⟶ b) :
    ((compareT m).map f).arrow = m.join b.of ⊚ T.map f := rfl
-- #endregion
end

-- #region programs
/-- Two programs that return lists. -/
def spell : Char → List Char
  | 'x' => ['a', 'b']
  | 'y' => []
  | c   => [c]

def twice (c : Char) : List Char := [c, c]

/-- The same programs, as arrows of the Kleisli category of the list monad. -/
def spellK : (⟨Char⟩ : Kl listM) ⟶ ⟨Char⟩ := spell
def twiceK : (⟨Char⟩ : Kl listM) ⟶ ⟨Char⟩ := twice

example : (twiceK ⊚ spellK : Char → List Char) 'x' = ['a', 'a', 'b', 'b'] := rfl
example : ((compareT listM).map spellK).arrow (['x', 'y', 'x'] : List Char) = ['a', 'b', 'a', 'b'] := rfl
-- #endregion

/-! ## Operations -/

-- #region powers
/-- `Xⁿ`: `n` elements of `X`, given as a function from the `n` places `0, …, n-1`. -/
abbrev Pow (X : Type) (n : Nat) : Type := Fin n → X

def none' {X : Type} : Pow X 0 := fun i => i.elim0
def one' {X : Type} (x : X) : Pow X 1 := fun _ => x
def pair {X : Type} (x y : X) : Pow X 2
  | 0 => x
  | 1 => y
def triple {X : Type} (x y z : X) : Pow X 3
  | 0 => x
  | 1 => y
  | 2 => z
-- #endregion

theorem pow_zero {X : Type} (v : Pow X 0) : v = none' := funext fun i => i.elim0
theorem pow_one {X : Type} (v : Pow X 1) : v = one' (v 0) := funext fun | 0 => rfl
theorem pow_two {X : Type} (v : Pow X 2) : v = pair (v 0) (v 1) := funext fun | 0 => rfl | 1 => rfl

-- #region signature
/-- A signature: names of operations, and for each name the number of its inputs. -/
structure Signature where
  Op    : Type
  arity : Op → Nat

/-- What the names mean on a set `X`: one function `Xⁿ → X` for each operation with `n` inputs. -/
abbrev Signature.Ops (S : Signature) (X : Type) : Type := (o : S.Op) → Pow X (S.arity o) → X
-- #endregion

-- #region mon-signature
inductive MonOp where | unit | mul
inductive GrpOp where | unit | mul | inv

abbrev monSig : Signature := ⟨MonOp, fun | .unit => 0 | .mul => 2⟩
abbrev grpSig : Signature := ⟨GrpOp, fun | .unit => 0 | .mul => 2 | .inv => 1⟩

def addition : grpSig.Ops Int
  | .unit, _ => 0
  | .mul, v  => v 0 + v 1
  | .inv, v  => - v 0

example : addition .mul (pair 5 3) = 8 := rfl
example : addition .inv (one' 5) = -5 := rfl
example : addition .unit none' = 0 := rfl
-- #endregion

-- #region sig-functor
/-- The functor of a signature: the name of an operation, together with its inputs. -/
def Signature.functor (S : Signature) : Functor Type Type where
  obj X := (o : S.Op) × Pow X (S.arity o)
  map f l := ⟨l.1, fun i => f (l.2 i)⟩
  map_id _ := rfl
  map_comp _ _ := rfl
-- #endregion

-- #region pack
/-- Many functions become one: look at the name, and use the function that belongs to it. -/
def pack {S : Signature} {X : Type} (ops : S.Ops X) : S.functor.obj X → X :=
  fun ⟨o, v⟩ => ops o v

/-- One function becomes many: fix the name, and leave the inputs open. -/
def unpack {S : Signature} {X : Type} (σ : S.functor.obj X → X) : S.Ops X :=
  fun o v => σ ⟨o, v⟩

example : pack addition ⟨.mul, pair 5 3⟩ = 8 := rfl
-- #endregion

-- #region either
/-- The sum type of the lecture, and its two functions. -/
def ofPair {M : Type} (unit : Unit → M) (mul : M × M → M) : Unit ⊕ (M × M) → M
  | .inl u => unit u
  | .inr p => mul p

example {M : Type} (σ : Unit ⊕ (M × M) → M) :
    ofPair (fun u => σ (.inl u)) (fun p => σ (.inr p)) = σ := by funext s; cases s <;> rfl

/-- Two inputs at once, or one after the other. -/
example {M : Type} (mul : M × M → M) : M → M → M := fun x y => mul (x, y)
-- #endregion

-- #region same-functor
/-- The functor of II 8.1 and the functor of the signature describe the same layers. -/
def toLayer {X : Type} : MonF X → monSig.functor.obj X
  | .unit    => ⟨.unit, none'⟩
  | .mul x y => ⟨.mul, pair x y⟩

def fromLayer {X : Type} : monSig.functor.obj X → MonF X
  | ⟨.unit, _⟩ => .unit
  | ⟨.mul, v⟩  => .mul (v 0) (v 1)

theorem from_to {X : Type} (l : MonF X) : fromLayer (toLayer l) = l := by cases l <;> rfl
theorem to_from {X : Type} (l : monSig.functor.obj X) : toLayer (fromLayer l) = l := by
  obtain ⟨o, v⟩ := l
  cases o with
  | unit => exact congrArg (Sigma.mk MonOp.unit) (pow_zero v).symm
  | mul  => exact congrArg (Sigma.mk MonOp.mul) (pow_two v).symm
-- #endregion

/-! ## A functor that is not made of operations -/

-- #region unordered
/-- Two pairs count as the same if one is the other, turned round. -/
def Swapped {X : Type} (p q : X × X) : Prop := q = (p.2, p.1)

/-- Unordered pairs. `Quot` glues related pairs together. -/
def unordered : Functor Type Type where
  obj X := Quot (Swapped (X := X))
  map f := Quot.lift (fun p => Quot.mk _ (f p.1, f p.2))
    fun p q (h : q = (p.2, p.1)) => by rw [h]; exact Quot.sound rfl
  map_id _ := by funext q; induction q using Quot.ind; rfl
  map_comp _ _ := by funext q; induction q using Quot.ind; rfl

/-- The pair of `false` and `true` is not moved, if `not` is applied inside. -/
def both : unordered.obj Bool := Quot.mk _ (false, true)
theorem both_fixed : unordered.map (A := Bool) (B := Bool) not both = both :=
  Quot.sound (r := Swapped) (a := (true, false)) (b := (false, true)) rfl
-- #endregion

-- #region not-operations
/-- No signature has this functor. -/
theorem not_from_operations (S : Signature)
    (φ : NatTrans unordered S.functor) (ψ : NatTrans S.functor unordered) : False := by
  -- `φ` sends the pair to some operation `o` with some inputs `v`
  let l : S.functor.obj Bool := φ.app Bool both
  have fixed : S.functor.map not l = l :=
    (congrFun (φ.naturality (A := Bool) (B := Bool) not) both).trans (congrArg (φ.app Bool) both_fixed)
  -- `not` does not move this layer, but it moves every input. So there are no inputs
  have noInput : Fin (S.arity l.1) → Empty := fun i => by
    have h : ∀ l' : S.functor.obj Bool, l' = l → S.functor.map not l' = l' := fun _ e => e ▸ fixed
    obtain ⟨o, v⟩ := l
    have same : (fun i => !(v i)) = v := eq_of_heq (Sigma.mk.inj fixed).2
    have : (!(v i)) = v i := congrFun same i
    cases hv : v i <;> rw [hv] at this <;> cases this
  -- an operation without inputs is there even over the empty type, and an unordered pair is not
  have bad : unordered.obj Empty := ψ.app Empty ⟨l.1, noInput⟩
  exact Quot.lift (fun p : Empty × Empty => p.1.elim) (fun p => p.1.elim) bad
-- #endregion

/-! ## Laws -/

-- #region sig-term
/-- Expressions: variables from `X`, and operations applied to expressions. -/
inductive Signature.Term (S : Signature) (X : Type) where
  | var (x : X)
  | op  (o : S.Op) (inputs : Fin (S.arity o) → S.Term X)

/-- Evaluate: the operations say what the names mean, `env` says what the variables mean. -/
def Signature.Term.eval {S : Signature} {A X : Type} (ops : S.Ops A) (env : X → A) : S.Term X → A
  | .var x       => env x
  | .op o inputs => ops o (fun i => (inputs i).eval ops env)
-- #endregion

-- #region law
/-- A law: a number of variables, and two expressions in them. -/
structure Law (S : Signature) where
  inputs : Nat
  left   : S.Term (Fin inputs)
  right  : S.Term (Fin inputs)

/-- Both sides are functions `Aⁿ → A`. The law holds if they are the same function. -/
def Law.Holds {S : Signature} (l : Law S) {A : Type} (ops : S.Ops A) : Prop :=
  (fun v : Pow A l.inputs => l.left.eval ops v) = (fun v => l.right.eval ops v)
-- #endregion

-- #region presentation
/-- Operations and laws, written down. Its models are the sets with operations that obey the laws. -/
structure Presentation where
  sig      : Signature
  LawName  : Type
  law      : LawName → Law sig

def Presentation.IsModel (P : Presentation) {A : Type} (ops : P.sig.Ops A) : Prop :=
  ∀ n, (P.law n).Holds ops
-- #endregion

-- #region mon-presentation
def e' {X : Type} : monSig.Term X := .op .unit none'
def mul' {X : Type} (s t : monSig.Term X) : monSig.Term X := .op .mul (pair s t)
def x' {n : Nat} (i : Fin n) : monSig.Term (Fin n) := .var i

inductive MonLaw where | unitLeft | unitRight | assoc

abbrev monoids : Presentation := ⟨monSig, MonLaw, fun
  | .unitLeft  => ⟨1, mul' e' (x' 0), x' 0⟩                                              -- e · x = x
  | .unitRight => ⟨1, mul' (x' 0) e', x' 0⟩                                              -- x · e = x
  | .assoc     => ⟨3, mul' (mul' (x' 0) (x' 1)) (x' 2), mul' (x' 0) (mul' (x' 1) (x' 2))⟩⟩ -- (x·y)·z = x·(y·z)
-- #endregion

-- #region mon-model
/-- The operations of a monoid `M`, one function for each name. -/
def monOps (M : Mon) : monSig.Ops M.Carrier
  | .unit, _ => M.one
  | .mul, v  => M.mul (v 0) (v 1)

theorem eval_mul {A X : Type} (ops : monSig.Ops A) (env : X → A) (s t : monSig.Term X) :
    (mul' s t).eval ops env = ops .mul (pair (s.eval ops env) (t.eval ops env)) :=
  congrArg (ops .mul) (pow_two _)
theorem eval_one {A X : Type} (ops : monSig.Ops A) (env : X → A) :
    (e' : monSig.Term X).eval ops env = ops .unit none' :=
  congrArg (ops .unit) (pow_zero _)

/-- Every monoid is a model … -/
theorem mon_is_model (M : Mon) : monoids.IsModel (monOps M)
  | .unitLeft  => funext fun v => M.one_mul (v 0)
  | .unitRight => funext fun v => M.mul_one (v 0)
  | .assoc     => funext fun v => M.mul_assoc (v 0) (v 1) (v 2)

/-- … and every model is a monoid. -/
def monOfModel {A : Type} (ops : monSig.Ops A) (h : monoids.IsModel ops) : Mon where
  Carrier := A
  one := ops .unit none'
  mul x y := ops .mul (pair x y)
  one_mul a := by
    have law := congrFun (h .unitLeft) (one' a)
    rw [eval_mul, eval_one] at law
    exact law
  mul_one a := by
    have law := congrFun (h .unitRight) (one' a)
    rw [eval_mul, eval_one] at law
    exact law
  mul_assoc a b c := by
    have law := congrFun (h .assoc) (triple a b c)
    rw [eval_mul, eval_mul, eval_mul, eval_mul] at law
    exact law
-- #endregion

/-! ## Powers, and laws as equations between arrows -/

-- #region assoc-arrows
section
variable {M : Type} (mul : M × M → M)

/-- Multiply the first two of three, and keep the third. Or keep the first. -/
def firstTwo : M × M × M → M × M := fun (x, y, z) => (mul (x, y), z)
def lastTwo  : M × M × M → M × M := fun (x, y, z) => (x, mul (y, z))

/-- Associativity without variables: two arrows from the third power to the first. -/
theorem assoc_iff : mul ∘ firstTwo mul = mul ∘ lastTwo mul
    ↔ ∀ x y z, mul (mul (x, y), z) = mul (x, mul (y, z)) :=
  ⟨fun h x y z => congrFun h (x, y, z), fun h => funext fun (x, y, z) => h x y z⟩
end
-- #endregion

-- #region bare-template
/-- A template that is too poor: two objects, and one arrow `m` from 2 to 1. -/
inductive Bare where | one | two

inductive Bare.Hom : Bare → Bare → Type where
  | id (a : Bare) : Bare.Hom a a
  | m : Bare.Hom .two .one

def Bare.comp : {a b c : Bare} → Bare.Hom b c → Bare.Hom a b → Bare.Hom a c
  | _, _, _, .id _, f => f
  | _, _, _, .m, .id _ => .m

instance : Category Bare where
  Hom := Bare.Hom
  id := .id
  comp := Bare.comp
  id_comp _ := rfl
  comp_id f := by cases f <;> rfl
  assoc h g f := by cases h <;> cases g <;> cases f <;> rfl

/-- Any function between any two types is a functor from it. Nothing says that `X₂` is `X₁ × X₁`. -/
def bareFunctor {X₂ X₁ : Type} (k : X₂ → X₁) : Functor Bare Type where
  obj | .one => X₁ | .two => X₂
  map | .id _ => fun x => x | .m => k
  map_id _ := rfl
  map_comp {a b c} g f := by cases g <;> cases f <;> rfl
-- #endregion

end Cats.III.L5_1
