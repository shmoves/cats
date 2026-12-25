/-
Lecture II 5.1: Yoneda embedding. Definitions used by the exercises.
-/
import Cats.Hom
import Cats.NatTrans
import Cats.I.L2_1.Defs
namespace Cats.II.L5_1
open Cats Cats.I.L2_1

universe u

/-! ## The two embeddings -/

section
variable (C : Type u) [Category.{u, 0} C]

-- #region yo
/-- `a ↦ C(-, a)`. An arrow `f : a ⟶ b` becomes "do `f` afterwards". Direction is kept. -/
def yo : Functor C (Functor (Op C) Type) where
  obj a := homTo a
  map {a b} f :=
    { app := fun x => fun (h : x.unop ⟶ a) => f ⊚ h
      naturality := fun k => by
        funext h
        exact Category.assoc (Obj := C) f h k }
  map_id a := by
    apply NatTrans.ext; intro x; funext h
    exact Category.id_comp (Obj := C) h
  map_comp g f := by
    apply NatTrans.ext; intro x; funext h
    exact Category.assoc (Obj := C) g f h
-- #endregion

-- #region coyo
/-- `a ↦ C(a, -)`. An arrow `f : b ⟶ a` becomes "do `f` first", from `C(a, -)` to `C(b, -)`.
    Direction is turned round, so the source is `Op C`. -/
def coyo : Functor (Op C) (Functor C Type) where
  obj a := homFrom a.unop
  map {a b} (f : b.unop ⟶ a.unop) :=
    { app := fun _ => fun (h : a.unop ⟶ _) => h ⊚ f
      naturality := fun k => by
        funext h
        exact (Category.assoc k h f).symm }
  map_id a := by
    apply NatTrans.ext; intro x; funext h
    exact Category.comp_id (Obj := C) h
  map_comp g f := by
    apply NatTrans.ext; intro x; funext h
    exact (Category.assoc (Obj := C) h f g).symm
-- #endregion
end

variable {C : Type u} [Category.{u, 0} C]

/-! ## The lemma, as it is needed here -/

-- #region lemma-reminder
/-- The heart of the lemma: `φ` is fixed by the one element `φ_a(id_a)`. -/
theorem determined {a : C} {F : Functor (Op C) Type} (φ : NatTrans (homTo a) F)
    {x : C} (h : x ⟶ a) :
    φ.app ⟨x⟩ h = F.map (A := ⟨a⟩) (B := ⟨x⟩) h (φ.app ⟨a⟩ (𝟙 a)) := by
  have sq := congrFun (φ.naturality (A := ⟨a⟩) (B := ⟨x⟩) h) (𝟙 a)
  calc φ.app ⟨x⟩ h
      = φ.app ⟨x⟩ (𝟙 a ⊚ h) := by rw [Category.id_comp]
    _ = F.map (A := ⟨a⟩) (B := ⟨x⟩) h (φ.app ⟨a⟩ (𝟙 a)) := sq.symm
-- #endregion

-- #region element
/-- What the lemma reads off: the element that `φ` makes of the identity. -/
def element {a : C} {F : Functor C Type} (φ : NatTrans (homFrom a) F) : F.obj a :=
  φ.app a (𝟙 a)
-- #endregion

-- #region representable-case
/-- The same for `F = C(-, b)`. There "`F` on `h`" is "compose with `h`", so `φ` is `f ⊚ -`. -/
theorem is_composition {a b : C} (φ : NatTrans (homTo a) (homTo b)) {x : C} (h : x ⟶ a) :
    φ.app ⟨x⟩ h = (φ.app ⟨a⟩ (𝟙 a) : a ⟶ b) ⊚ h :=
  determined φ h
-- #endregion

-- #region compare
/-- If `C(-, a)` and `C(-, b)` are isomorphic functors, then `a` and `b` are isomorphic objects.
    The arrow is what `φ` makes of the identity. -/
theorem iso_of_natural {a b : C} (φ : NatTrans (homTo a) (homTo b))
    (ψ : NatTrans (homTo b) (homTo a))
    (back : ∀ x h, ψ.app x (φ.app x h) = h) (forth : ∀ x k, φ.app x (ψ.app x k) = k) :
    IsIso (φ.app ⟨a⟩ (𝟙 a) : a ⟶ b) := by
  refine ⟨ψ.app ⟨b⟩ (𝟙 b), ?_, ?_⟩
  · -- `g ⊚ f` is `ψ` applied to `f`, and `f` is `φ` applied to the identity
    exact (is_composition ψ (φ.app ⟨a⟩ (𝟙 a))).symm.trans (back ⟨a⟩ (𝟙 a))
  · exact (is_composition φ (ψ.app ⟨b⟩ (𝟙 b))).symm.trans (forth ⟨b⟩ (𝟙 b))
-- #endregion

/-! ## Products again, in one line -/

-- #region is-product
/-- `p` with `p₁`, `p₂` is a product: arrows into `p` are pairs of arrows, in exactly one way. -/
structure IsProduct (a b p : C) (p₁ : p ⟶ a) (p₂ : p ⟶ b) where
  pair : {x : C} → (x ⟶ a) → (x ⟶ b) → (x ⟶ p)
  fst : ∀ {x : C} (u : x ⟶ a) (v : x ⟶ b), p₁ ⊚ pair u v = u
  snd : ∀ {x : C} (u : x ⟶ a) (v : x ⟶ b), p₂ ⊚ pair u v = v
  only : ∀ {x : C} (h k : x ⟶ p), p₁ ⊚ h = p₁ ⊚ k → p₂ ⊚ h = p₂ ⊚ k → h = k
-- #endregion

-- #region products-iso
/-- Pass from arrows into `p` to arrows into `q`, through pairs. This is natural. -/
def across {a b p q : C} {p₁ : p ⟶ a} {p₂ : p ⟶ b} {q₁ : q ⟶ a} {q₂ : q ⟶ b}
    (Q : IsProduct a b q q₁ q₂) : NatTrans (homTo p) (homTo q) where
  app x := fun (h : x.unop ⟶ p) => Q.pair (p₁ ⊚ h) (p₂ ⊚ h)
  naturality {x y} k := by
    funext h
    apply Q.only (x := y.unop)
    · exact ((Category.assoc (Obj := C) q₁ _ k).symm.trans
        (congrArg (Category.comp (Obj := C) · k) (Q.fst _ _))).trans
        ((Category.assoc (Obj := C) p₁ h k).trans (Q.fst _ _).symm)
    · exact ((Category.assoc (Obj := C) q₂ _ k).symm.trans
        (congrArg (Category.comp (Obj := C) · k) (Q.snd _ _))).trans
        ((Category.assoc (Obj := C) p₂ h k).trans (Q.snd _ _).symm)

/-- Two products of the same objects are isomorphic, by comparing arrows. -/
theorem products_iso {a b p q : C} {p₁ : p ⟶ a} {p₂ : p ⟶ b} {q₁ : q ⟶ a} {q₂ : q ⟶ b}
    (P : IsProduct a b p p₁ p₂) (Q : IsProduct a b q q₁ q₂) :
    IsIso (Q.pair (p₁ ⊚ 𝟙 p) (p₂ ⊚ 𝟙 p)) := by
  refine iso_of_natural (across (p₁ := p₁) (p₂ := p₂) Q) (across (p₁ := q₁) (p₂ := q₂) P) ?_ ?_
  · intro x h
    apply P.only
    · exact (P.fst _ _).trans (Q.fst _ _)
    · exact (P.snd _ _).trans (Q.snd _ _)
  · intro x k
    apply Q.only
    · exact (Q.fst _ _).trans (P.fst _ _)
    · exact (Q.snd _ _).trans (P.snd _ _)
-- #endregion

/-! ## A category with two objects whose functors are graphs -/

-- #region arrow-shape
/-- `V` for vertex, `E` for edge. -/
inductive Shape where
  | V | E

/-- Two parallel arrows `s, t : V ⟶ E`, and the identities. -/
inductive Step : Shape → Shape → Type where
  | stay (x : Shape) : Step x x
  | s : Step .V .E
  | t : Step .V .E

instance : Category Shape where
  Hom := Step
  id := .stay
  comp
    | g, .stay _ => g
    | .stay _, f => f
  id_comp f := by cases f <;> rfl
  comp_id _ := rfl
  assoc h g f := by cases f <;> cases g <;> cases h <;> rfl
-- #endregion

-- #region graph
/-- A graph: some vertices, some edges, and where each edge starts and ends. -/
structure Graph where
  vertices : Type
  edges : Type
  source : edges → vertices
  target : edges → vertices

/-- One set for each object … -/
def Graph.at (G : Graph) : Shape → Type
  | .V => G.vertices
  | .E => G.edges

/-- … and one function for each arrow, against its direction: `s : V ⟶ E` sends edges to vertices. -/
def Graph.along (G : Graph) : {x y : Shape} → Step y x → G.at x → G.at y
  | _, _, .stay _ => fun p => p
  | _, _, .s      => G.source
  | _, _, .t      => G.target

/-- Together: a graph is a functor from `Op Shape`. -/
def Graph.functor (G : Graph) : Functor (Op Shape) Type where
  obj x := G.at x.unop
  map k := G.along k
  map_id _ := rfl
  map_comp {x y z} (g : Step z.unop y.unop) (f : Step y.unop x.unop) := by
    obtain ⟨x⟩ := x; obtain ⟨y⟩ := y; obtain ⟨z⟩ := z
    cases g <;> cases f <;> rfl
-- #endregion

/-! ## As many arrows from everywhere, and still not isomorphic -/

-- #region twins
inductive Twin where
  | a | b

/-- Between any two objects there are exactly two arrows, `false` and `true`. On one object
    `true` is the identity. All composites without an identity are `false`. -/
instance : Category Twin where
  Hom _ _ := Bool
  id _ := true
  comp {x y z} g f := match x, y, z with
    | .a, .a, _ | .b, .b, _ => if f then g else false
    | _, .a, .a | _, .b, .b => if g then f else false
    | _, _, _ => false
  id_comp {x y} f := by cases x <;> cases y <;> cases f <;> rfl
  comp_id {x y} f := by cases x <;> cases y <;> cases f <;> rfl
  assoc {w x y z} h g f := by
    cases w <;> cases x <;> cases y <;> cases z <;> cases h <;> cases g <;> cases f <;> rfl

/-- No arrow from `a` to `b` can be undone. -/
theorem twins_differ (f : Twin.a ⟶ Twin.b) : ¬ IsIso f := by
  intro ⟨g, h, _⟩
  have h : false = true := h
  contradiction
-- #endregion

/-! ## Orders -/

-- #region down-sets
/-- For a reflexive and transitive relation: `a ≤ b` says the same as "everything below `a` is
    below `b`". -/
theorem le_iff_below {P : Type u} (le : P → P → Prop) (refl : ∀ a, le a a)
    (trans : ∀ a b c, le a b → le b c → le a c) (a b : P) :
    le a b ↔ ∀ x, le x a → le x b :=
  ⟨fun hab x hxa => trans x a b hxa hab,   -- compose after
   fun all => all a (refl a)⟩              -- ask at `a`, with the identity
-- #endregion

/-! ## Programs -/

-- #region from-to
/-- An arrow `B → A`, hidden in a function that works for every result type `X`. -/
def fromY {A B : Type} (btoa : B → A) : {X : Type} → (A → X) → (B → X) :=
  fun k b => k (btoa b)

/-- Get it out again: ask for `X = A` and hand over the identity. -/
def toY {A B : Type} (poly : {X : Type} → (A → X) → (B → X)) : B → A :=
  poly id
-- #endregion

-- #region tally
def digits (n : Nat) : Nat := (toString n).length
def shout (n : Nat) : String := toString n ++ "!"

/-- `length`, with its result handed to a continuation `k`. -/
def lengthK : {X : Type} → (Nat → X) → (String → X) := fromY String.length

example : lengthK shout "cat" = "3!" := by decide
example : toY lengthK "cat" = 3 := by decide
-- #endregion

-- #region dlist
/-- A list, stored as the function "put me in front". -/
def DList (A : Type) : Type := List A → List A

def DList.of {A : Type} (xs : List A) : DList A := fun rest => xs ++ rest   -- `xs ⊚ -`
def DList.toList {A : Type} (d : DList A) : List A := d []                  -- ask at the identity
def DList.append {A : Type} (d e : DList A) : DList A := fun rest => d (e rest)
-- #endregion

-- #region exponent-law
/-- One link of the chain for `A^(B+C) ≅ A^B × A^C`, read at an arbitrary type `X`. -/
def link {A B C : Type} (X : Type) (u : X → (B ⊕ C → A)) : X → (B → A) × (C → A) :=
  fun x => (fun b => u x (.inl b), fun c => u x (.inr c))

/-- It is natural: composing with `k : Y → X` first makes no difference. By definition. -/
example {A B C X Y : Type} (k : Y → X) (u : X → (B ⊕ C → A)) :
    link Y (u ∘ k) = link X u ∘ k := rfl

/-- Put `X = A^(B+C)` and hand over the identity. Out comes the isomorphism. -/
def split {A B C : Type} : (B ⊕ C → A) → (B → A) × (C → A) := link _ id

example {A B C : Type} (g : B ⊕ C → A) : split g = (g ∘ .inl, g ∘ .inr) := rfl
-- #endregion

end Cats.II.L5_1
