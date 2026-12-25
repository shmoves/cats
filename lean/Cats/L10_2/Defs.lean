/-
Lecture 10.2: monoids without elements, monoidal categories, and monads as monoids.
-/
import Cats.NatTrans
namespace Cats.L10_2

universe u v

/-! ## The laws, with elements and without -/

-- #region elem-monoid
/-- A monoid on the set `M`. The operation takes a pair, and the unit is a function out of a point.
The laws are still written with elements `x y z`. -/
structure ElemMonoid (M : Type) where
  mu  : M × M → M
  eta : Unit → M
  assoc : ∀ x y z, mu (mu (x, y), z) = mu (x, mu (y, z))
  left  : ∀ x, mu (eta (), x) = x
  right : ∀ x, mu (x, eta ()) = x
-- #endregion

-- #region times
/-- `times f g` is `f × g`: apply `f` to the first part of a pair and `g` to the second. -/
def times {A A' B B' : Type} (f : A → A') (g : B → B') : A × B → A' × B' :=
  fun p => (f p.1, g p.2)
-- #endregion

-- #region alpha-lambda-rho
def alpha {A B X : Type} : (A × B) × X → A × (B × X) := fun ((a, b), x) => (a, (b, x))
def lam {A : Type} : Unit × A → A := fun ((), a) => a
def rho {A : Type} : A × Unit → A := fun (a, ()) => a
-- #endregion

-- #region arrow-monoid
/-- The same data. The laws are equations between functions, and no element occurs. -/
structure ArrowMonoid (M : Type) where
  mu  : M × M → M
  eta : Unit → M
  assoc : mu ∘ times mu id = mu ∘ times id mu ∘ alpha
  left  : mu ∘ times eta id = lam
  right : mu ∘ times id eta = rho
-- #endregion

/-! ## Monoidal categories and monoid objects -/

-- #region monoidal
/-- A choice of tensor product and unit object on a category `C`, with `α`, `lam`, `rho`. -/
structure Monoidal (C : Type u) [Category.{u, v} C] where
  tensor : Functor (C × C) C
  unit   : C
  α      : ∀ A B X : C, tensor.obj (tensor.obj (A, B), X) ⟶ tensor.obj (A, tensor.obj (B, X))
  αInv   : ∀ A B X : C, tensor.obj (A, tensor.obj (B, X)) ⟶ tensor.obj (tensor.obj (A, B), X)
  lam    : ∀ A : C, tensor.obj (unit, A) ⟶ A
  lamInv : ∀ A : C, A ⟶ tensor.obj (unit, A)
  rho    : ∀ A : C, tensor.obj (A, unit) ⟶ A
  rhoInv : ∀ A : C, A ⟶ tensor.obj (A, unit)
-- #endregion

-- #region tensor-hom
/-- `f ⊗ g` for arrows: the tensor is a functor of two arguments, so it acts on pairs of arrows. -/
def Monoidal.hom {C : Type u} [Category.{u, v} C] (V : Monoidal C) {A A' B B' : C}
    (f : A ⟶ A') (g : B ⟶ B') : V.tensor.obj (A, B) ⟶ V.tensor.obj (A', B') :=
  V.tensor.map (A := (A, B)) (B := (A', B')) (f, g)
-- #endregion

-- #region monoidal-laws
/-- What the data must satisfy. -/
structure Monoidal.Lawful {C : Type u} [Category.{u, v} C] (V : Monoidal C) : Prop where
  α_iso   : ∀ A B X, V.αInv A B X ⊚ V.α A B X = 𝟙 _ ∧ V.α A B X ⊚ V.αInv A B X = 𝟙 _
  lam_iso : ∀ A, V.lamInv A ⊚ V.lam A = 𝟙 _ ∧ V.lam A ⊚ V.lamInv A = 𝟙 _
  rho_iso : ∀ A, V.rhoInv A ⊚ V.rho A = 𝟙 _ ∧ V.rho A ⊚ V.rhoInv A = 𝟙 _
  α_nat   : ∀ {A A' B B' X X' : C} (f : A ⟶ A') (g : B ⟶ B') (h : X ⟶ X'),
              V.hom f (V.hom g h) ⊚ V.α A B X = V.α A' B' X' ⊚ V.hom (V.hom f g) h
  lam_nat : ∀ {A A' : C} (f : A ⟶ A'), f ⊚ V.lam A = V.lam A' ⊚ V.hom (𝟙 _) f
  rho_nat : ∀ {A A' : C} (f : A ⟶ A'), f ⊚ V.rho A = V.rho A' ⊚ V.hom f (𝟙 _)
  triangle : ∀ A B, V.hom (𝟙 A) (V.lam B) ⊚ V.α A V.unit B = V.hom (V.rho A) (𝟙 B)
  pentagon : ∀ A B X Y, V.α A B (V.tensor.obj (X, Y)) ⊚ V.α (V.tensor.obj (A, B)) X Y
              = V.hom (𝟙 A) (V.α B X Y) ⊚ V.α A (V.tensor.obj (B, X)) Y ⊚ V.hom (V.α A B X) (𝟙 Y)
-- #endregion

-- #region monoid-object
/-- A monoid in the monoidal category `(C, V)`: an object `M` with two arrows and three laws. -/
structure MonoidObj {C : Type u} [Category.{u, v} C] (V : Monoidal C) (M : C) where
  mu  : V.tensor.obj (M, M) ⟶ M
  eta : V.unit ⟶ M
  assoc : mu ⊚ V.hom mu (𝟙 M) = mu ⊚ V.hom (𝟙 M) mu ⊚ V.α M M M
  left  : mu ⊚ V.hom eta (𝟙 M) = V.lam M
  right : mu ⊚ V.hom (𝟙 M) eta = V.rho M
-- #endregion

/-! ## Two tensors on the same category of types -/

-- #region pairs
/-- Types with pairs. The unit is the type with one value. -/
def pairs : Monoidal Type where
  tensor :=
    { obj := fun P => P.1 × P.2
      map := fun f => times f.1 f.2
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  unit := Unit
  α _ _ _ := alpha
  αInv _ _ _ := fun (a, (b, x)) => ((a, b), x)
  lam _ := lam
  lamInv _ := fun a => ((), a)
  rho _ := rho
  rhoInv _ := fun a => (a, ())
-- #endregion

-- #region pairs-lawful
theorem pairs_lawful : pairs.Lawful where
  α_iso _ _ _ := ⟨rfl, rfl⟩
  lam_iso _ := ⟨rfl, rfl⟩
  rho_iso _ := ⟨rfl, rfl⟩
  α_nat _ _ _ := rfl
  lam_nat _ := rfl
  rho_nat _ := rfl
  triangle _ _ := rfl
  pentagon _ _ _ _ := rfl
-- #endregion

-- #region sums
def plus {A A' B B' : Type} (f : A → A') (g : B → B') : A ⊕ B → A' ⊕ B'
  | .inl a => .inl (f a)
  | .inr b => .inr (g b)

/-- Types with tagged sums. The unit is the type without values. -/
def sums : Monoidal Type where
  tensor :=
    { obj := fun P => P.1 ⊕ P.2
      map := fun f => plus f.1 f.2
      map_id := fun _ => by funext v; cases v <;> rfl
      map_comp := fun _ _ => by funext v; cases v <;> rfl }
  unit := Empty
  α _ _ _ := fun
    | .inl (.inl a) => .inl a
    | .inl (.inr b) => .inr (.inl b)
    | .inr x => .inr (.inr x)
  αInv _ _ _ := fun
    | .inl a => .inl (.inl a)
    | .inr (.inl b) => .inl (.inr b)
    | .inr (.inr x) => .inr x
  lam _ := fun | .inr a => a
  lamInv _ := .inr
  rho _ := fun | .inl a => a
  rhoInv _ := .inl
-- #endregion

theorem sums_lawful : sums.Lawful where
  α_iso _ _ _ := ⟨by funext v; rcases v with (_ | _) | _ <;> rfl, by funext v; rcases v with _ | _ | _ <;> rfl⟩
  lam_iso _ := ⟨by funext v; rcases v with e | _; exact e.elim; rfl, rfl⟩
  rho_iso _ := ⟨by funext v; rcases v with _ | e; rfl; exact e.elim, rfl⟩
  α_nat _ _ _ := by funext v; rcases v with (_ | _) | _ <;> rfl
  lam_nat _ := by funext v; rcases v with e | _; exact e.elim; rfl
  rho_nat _ := by funext v; rcases v with _ | e; rfl; exact e.elim
  triangle _ _ := by funext v; rcases v with (_ | e) | _; rfl; exact e.elim; rfl
  pentagon _ _ _ _ := by funext v; rcases v with ((_ | _) | _) | _ <;> rfl

/-! ## Endofunctors with composition -/

variable {C : Type u} [Category.{u, v} C]

-- #region hcomp
/-- `hcomp β α` is the horizontal composite: `β` acts on the outer functor, `α` on the inner one. -/
def hcomp {G G' F F' : Functor C C} (β : NatTrans G G') (α : NatTrans F F') :
    NatTrans (G.comp F) (G'.comp F') where
  app A := β.app (F'.obj A) ⊚ G.map (α.app A)
  naturality {A B} f := by
    show G'.map (F'.map f) ⊚ (β.app (F'.obj A) ⊚ G.map (α.app A))
       = (β.app (F'.obj B) ⊚ G.map (α.app B)) ⊚ G.map (F.map f)
    rw [← Category.assoc, β.naturality, Category.assoc, ← G.map_comp, α.naturality, G.map_comp,
      Category.assoc]
-- #endregion

-- #region endo
/-- Endofunctors of `C` with composition as tensor. `α`, `lam` and `rho` are identities. -/
def endo (C : Type u) [Category.{u, v} C] : Monoidal (Functor C C) where
  tensor :=
    { obj := fun P => P.1.comp P.2
      map := fun p => hcomp p.1 p.2
      map_id := fun P => NatTrans.ext fun A => by
        show 𝟙 _ ⊚ P.1.map (𝟙 _) = 𝟙 _
        rw [P.1.map_id, Category.id_comp]
      map_comp := fun {P Q R} q p => NatTrans.ext fun A => by
        show (q.1.app _ ⊚ p.1.app _) ⊚ P.1.map (q.2.app A ⊚ p.2.app A)
           = (q.1.app _ ⊚ Q.1.map (q.2.app A)) ⊚ (p.1.app _ ⊚ P.1.map (p.2.app A))
        rw [P.1.map_comp, Category.assoc, Category.assoc, ← Category.assoc (p.1.app _),
          ← p.1.naturality, Category.assoc] }
  unit := Functor.id C
  α H G F := NatTrans.id (H.comp (G.comp F))
  αInv H G F := NatTrans.id (H.comp (G.comp F))
  lam F := NatTrans.id F
  lamInv F := NatTrans.id F
  rho F := NatTrans.id F
  rhoInv F := NatTrans.id F
-- #endregion

-- #region strict
/-- The laws of this tensor are equalities, by computation. -/
theorem comp_assoc (H G F : Functor C C) : (H.comp G).comp F = H.comp (G.comp F) := rfl
theorem id_comp (F : Functor C C) : (Functor.id C).comp F = F := rfl
theorem comp_id (F : Functor C C) : F.comp (Functor.id C) = F := rfl
-- #endregion

theorem endo_lawful : (endo C).Lawful where
  α_iso _ _ _ := ⟨Category.id_comp (Obj := Functor C C) _, Category.id_comp (Obj := Functor C C) _⟩
  lam_iso _ := ⟨Category.id_comp (Obj := Functor C C) _, Category.id_comp (Obj := Functor C C) _⟩
  rho_iso _ := ⟨Category.id_comp (Obj := Functor C C) _, Category.id_comp (Obj := Functor C C) _⟩
  α_nat {H H' G G' F F'} h g f := NatTrans.ext fun A => by
    show (h.app _ ⊚ H.map (g.app _ ⊚ G.map (f.app A))) ⊚ 𝟙 _
       = 𝟙 _ ⊚ ((h.app _ ⊚ H.map (g.app _)) ⊚ H.map (G.map (f.app A)))
    rw [Category.comp_id, Category.id_comp, H.map_comp, Category.assoc]
  lam_nat {F G} f := NatTrans.ext fun A => by
    show f.app A ⊚ 𝟙 _ = 𝟙 _ ⊚ (𝟙 _ ⊚ f.app A)
    rw [Category.comp_id, Category.id_comp, Category.id_comp]
  rho_nat {F G} f := NatTrans.ext fun A => by
    show f.app A ⊚ 𝟙 _ = 𝟙 _ ⊚ (f.app A ⊚ F.map (𝟙 A))
    rw [Category.comp_id, Category.id_comp, F.map_id]; exact (Category.comp_id _).symm
  triangle G F := NatTrans.ext fun A => by
    show (𝟙 _ ⊚ G.map (𝟙 _)) ⊚ 𝟙 _ = 𝟙 _ ⊚ G.map (𝟙 _)
    rw [Category.comp_id]
  pentagon K H G F := NatTrans.ext fun A => by
    have e : ∀ {X : C}, 𝟙 X ⊚ 𝟙 X = 𝟙 X := Category.id_comp _
    have k : K.map (H.map (G.map (𝟙 (F.obj A)))) = 𝟙 _ := by rw [G.map_id, H.map_id, K.map_id]
    have k' : K.map (𝟙 (H.obj (G.obj (F.obj A)))) = 𝟙 _ := K.map_id _
    show 𝟙 (K.obj (H.obj (G.obj (F.obj A)))) ⊚ 𝟙 (K.obj (H.obj (G.obj (F.obj A))))
       = (𝟙 _ ⊚ K.map (𝟙 (H.obj (G.obj (F.obj A)))))
         ⊚ (𝟙 _ ⊚ (𝟙 _ ⊚ K.map (H.map (G.map (𝟙 (F.obj A))))))
    rw [k, k', e, e, e]

/-! ## Monads -/

-- #region monad
/-- A monad on `C`, written out in components: a functor `T`, `η`, `μ` and three laws. -/
structure MonadOn (T : Functor C C) where
  eta : NatTrans (Functor.id C) T
  mu  : NatTrans (T.comp T) T
  assoc : ∀ A, mu.app A ⊚ mu.app (T.obj A) = mu.app A ⊚ T.map (mu.app A)
  left  : ∀ A, mu.app A ⊚ eta.app (T.obj A) = 𝟙 (T.obj A)
  right : ∀ A, mu.app A ⊚ T.map (eta.app A) = 𝟙 (T.obj A)
-- #endregion

-- #region whisker
/-- `μ ⊗ id` flattens the two outer layers, `id ⊗ μ` works inside the outermost layer. -/
theorem hom_id_right {G G' : Functor C C} (β : NatTrans G G') (F : Functor C C) (A : C) :
    ((endo C).hom β (𝟙 F)).app A = β.app (F.obj A) := by
  show β.app (F.obj A) ⊚ G.map (𝟙 (F.obj A)) = _
  rw [G.map_id]; exact Category.comp_id _

theorem hom_id_left (G : Functor C C) {F F' : Functor C C} (α : NatTrans F F') (A : C) :
    ((endo C).hom (𝟙 G) α).app A = G.map (α.app A) :=
  Category.id_comp _
-- #endregion

/-- Equal natural transformations have equal components. -/
theorem same_at {F G : Functor C C} {α β : NatTrans F G} (h : α = β) (A : C) :
    α.app A = β.app A := congrArg (fun n => n.app A) h

-- #region sides
/-- The two sides of the associative law, and the two unit laws, at the object `A`. -/
theorem outer_first {T : Functor C C} (μ : NatTrans (T.comp T) T) (A : C) :
    NatTrans.app (μ ⊚ (endo C).hom μ (𝟙 T)) A = μ.app A ⊚ μ.app (T.obj A) :=
  congrArg (μ.app A ⊚ ·) (hom_id_right μ T A)

theorem inner_first {T : Functor C C} (μ : NatTrans (T.comp T) T) (A : C) :
    NatTrans.app (μ ⊚ (endo C).hom (𝟙 T) μ ⊚ (endo C).α T T T) A = μ.app A ⊚ T.map (μ.app A) :=
  congrArg (μ.app A ⊚ ·) ((Category.comp_id _).trans (hom_id_left T μ A))

theorem eta_outside {T : Functor C C} (μ : NatTrans (T.comp T) T) (η : NatTrans (Functor.id C) T)
    (A : C) : NatTrans.app (μ ⊚ (endo C).hom η (𝟙 T)) A = μ.app A ⊚ η.app (T.obj A) :=
  congrArg (μ.app A ⊚ ·) (hom_id_right η T A)

theorem eta_inside {T : Functor C C} (μ : NatTrans (T.comp T) T) (η : NatTrans (Functor.id C) T)
    (A : C) : NatTrans.app (μ ⊚ (endo C).hom (𝟙 T) η) A = μ.app A ⊚ T.map (η.app A) :=
  congrArg (μ.app A ⊚ ·) (hom_id_left T η A)
-- #endregion

-- #region the-sentence
/-- From a monoid in the category of endofunctors to a monad … -/
def MonoidObj.toMonad {T : Functor C C} (m : MonoidObj (endo C) T) : MonadOn T where
  eta := m.eta
  mu  := m.mu
  assoc A := (outer_first m.mu A).symm.trans ((same_at m.assoc A).trans (inner_first m.mu A))
  left A  := (eta_outside (T := T) m.mu m.eta A).symm.trans (same_at m.left A)
  right A := (eta_inside (T := T) m.mu m.eta A).symm.trans (same_at m.right A)

/-- … and back. The data are handed over unchanged in both directions. -/
def MonadOn.toMonoid {T : Functor C C} (m : MonadOn T) : MonoidObj (endo C) T where
  eta := m.eta
  mu  := m.mu
  assoc := NatTrans.ext fun A => (outer_first m.mu A).trans ((m.assoc A).trans (inner_first m.mu A).symm)
  left  := NatTrans.ext fun A => (eta_outside m.mu m.eta A).trans (m.left A)
  right := NatTrans.ext fun A => (eta_inside m.mu m.eta A).trans (m.right A)
-- #endregion

-- #region round-trips
theorem round_trip₁ {T : Functor C C} (m : MonoidObj (endo C) T) : m.toMonad.toMonoid = m := rfl
theorem round_trip₂ {T : Functor C C} (m : MonadOn T) : m.toMonoid.toMonad = m := rfl
-- #endregion

/-! ## The list monad -/

-- #region list-functor
def listF : Functor Type Type where
  obj A := List A
  map f := List.map f
  map_id _ := by funext xs; exact List.map_id xs
  map_comp g f := by funext xs; exact (List.map_map (g := g) (f := f)).symm
-- #endregion

-- #region flatten
/-- Remove one layer of brackets. (Lean's library has it as `List.flatten`.) -/
def flat {A : Type} : List (List A) → List A
  | [] => []
  | xs :: xss => xs ++ flat xss

theorem flat_append {A : Type} (xss yss : List (List A)) :
    flat (xss ++ yss) = flat xss ++ flat yss := by
  induction xss with
  | nil => rfl
  | cons xs xss ih => simp [flat, ih, List.append_assoc]
-- #endregion

-- #region flat-laws
theorem flat_map {A B : Type} (f : A → B) (xss : List (List A)) :
    List.map f (flat xss) = flat (List.map (List.map f) xss) := by
  induction xss with
  | nil => rfl
  | cons xs xss ih => simp [flat, ih]

theorem flat_flat {A : Type} (xsss : List (List (List A))) :
    flat (flat xsss) = flat (List.map flat xsss) := by
  induction xsss with
  | nil => rfl
  | cons xss xsss ih => simp [flat, flat_append, ih]

theorem flat_singletons {A : Type} (xs : List A) : flat (List.map (fun x => [x]) xs) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [flat, ih]
-- #endregion

-- #region list-monad
def listMonad : MonadOn listF where
  eta := { app := fun _ x => [x], naturality := fun _ => rfl }
  mu  := { app := fun _ => flat, naturality := fun f => funext (flat_map f) }
  assoc _ := funext flat_flat
  left  _ := funext List.append_nil
  right _ := funext flat_singletons
-- #endregion

-- #region list-monoid
/-- `List` is a monoid in the category of endofunctors. -/
def listMonoid : MonoidObj (endo Type) listF := listMonad.toMonoid
-- #endregion

-- #region with-pairs
/-- Another tensor on endofunctors of types: `(G × F) A = G A × F A`. Its unit is constantly `Unit`. -/
def withPairs : Monoidal (Functor Type Type) where
  tensor :=
    { obj := fun P =>
        { obj := fun A => P.1.obj A × P.2.obj A
          map := fun f => times (P.1.map f) (P.2.map f)
          map_id := fun A => by rw [P.1.map_id, P.2.map_id]; rfl
          map_comp := fun g f => by rw [P.1.map_comp, P.2.map_comp]; rfl }
      map := fun {P Q} p =>
        { app := fun A => times (p.1.app A) (p.2.app A)
          naturality := fun {A B} f => funext fun v =>
            Prod.ext (congrFun (p.1.naturality f) v.1) (congrFun (p.2.naturality f) v.2) }
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  unit := { obj := fun _ => Unit, map := fun _ => id, map_id := fun _ => rfl, map_comp := fun _ _ => rfl }
  α _ _ _ := { app := fun _ => alpha, naturality := fun _ => rfl }
  αInv _ _ _ := { app := fun _ => fun (a, (b, x)) => ((a, b), x), naturality := fun _ => rfl }
  lam _ := { app := fun _ => lam, naturality := fun _ => rfl }
  lamInv _ := { app := fun _ a => ((), a), naturality := fun _ => rfl }
  rho _ := { app := fun _ => rho, naturality := fun _ => rfl }
  rhoInv _ := { app := fun _ a => (a, ()), naturality := fun _ => rfl }
-- #endregion

theorem withPairs_lawful : withPairs.Lawful where
  α_iso _ _ _ := ⟨rfl, rfl⟩
  lam_iso _ := ⟨rfl, rfl⟩
  rho_iso _ := ⟨rfl, rfl⟩
  α_nat _ _ _ := rfl
  lam_nat _ := rfl
  rho_nat _ := rfl
  triangle _ _ := rfl
  pentagon _ _ _ _ := rfl

-- #region list-values
example : flat (flat [[[1, 2], [3]], [[4]]]) = [1, 2, 3, 4] := rfl
example : flat (List.map flat [[[1, 2], [3]], [[4]]]) = [1, 2, 3, 4] := rfl
example : flat [[[1, 2], [3]], [[4]]] = [[1, 2], [3], [4]] := rfl
example : List.map flat [[[1, 2], [3]], [[4]]] = [[1, 2, 3], [4]] := rfl
-- #endregion

end Cats.L10_2
