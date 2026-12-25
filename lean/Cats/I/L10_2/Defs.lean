/-
Lecture 10.2: monoids without elements, and monads as monoids.
Monoidal categories come from Lecture 7.2 (`Tensor`), monads from Lecture 10.1 (`MonadOn`).
-/
import Cats.I.L7_2.Defs
import Cats.I.L10_1.Defs
namespace Cats.I.L10_2
open Cats.I.L7_2 (Iso Tensor plusF)
open Cats.I.L10_1 (MonadOn outside inside)

universe u v

/-! ## The laws, with elements and without -/

-- #region elem-monoid
/-- A monoid on the set `M`. The operation takes a pair, and the unit is a function out of a point.
The laws are still written with elements `x y z`. -/
structure ElemMonoid (M : Type) where
  μ : M × M → M
  η : Unit → M
  assoc : ∀ x y z, μ (μ (x, y), z) = μ (x, μ (y, z))
  left  : ∀ x, μ (η (), x) = x
  right : ∀ x, μ (x, η ()) = x
-- #endregion

-- #region cross
/-- `cross f g` is `f × g`: apply `f` to the first part of a pair and `g` to the second. -/
def cross {A A' B B' : Type} (f : A → A') (g : B → B') : A × B → A' × B' :=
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
  μ : M × M → M
  η : Unit → M
  assoc : μ ∘ cross μ id = μ ∘ cross id μ ∘ alpha
  left  : μ ∘ cross η id = lam
  right : μ ∘ cross id η = rho
-- #endregion

/-! ## Monoid objects, in the monoidal categories of Lecture 7.2 -/

-- #region monoid-object
/-- A monoid in the category `C` with tensor `V`: an object `M` with two arrows and three laws. -/
structure MonoidObj {C : Type u} [Category.{u, v} C] (V : Tensor C) (M : C) where
  μ : V.ob M M ⟶ M
  η : V.unit ⟶ M
  assoc : μ ⊚ V.ar μ (𝟙 M) = μ ⊚ V.ar (𝟙 M) μ ⊚ (V.assoc M M M).to
  left  : μ ⊚ V.ar η (𝟙 M) = (V.left M).to
  right : μ ⊚ V.ar (𝟙 M) η = (V.right M).to
-- #endregion

/-- For types with pairs (`L7_2.times`), a monoid object is an `ArrowMonoid`. Nothing changes but names. -/
def ArrowMonoid.toObj {M : Type} (m : ArrowMonoid M) : MonoidObj L7_2.times M where
  μ := m.μ
  η := m.η
  assoc := m.assoc
  left  := m.left
  right := m.right

-- #region sums
/-- Types with tagged sums. The unit is the type without values. -/
def sums : Tensor Type where
  bi   := plusF
  unit := Empty
  assoc _ _ _ := { to   := fun
                     | .inl (.inl a) => .inl a
                     | .inl (.inr b) => .inr (.inl b)
                     | .inr c        => .inr (.inr c)
                   back := fun
                     | .inl a        => .inl (.inl a)
                     | .inr (.inl b) => .inl (.inr b)
                     | .inr (.inr c) => .inr c
                   back_to := by funext v; rcases v with (_ | _) | _ <;> rfl
                   to_back := by funext v; rcases v with _ | _ | _ <;> rfl }
  left _  := { to   := fun | .inr a => a
               back := .inr
               back_to := by funext v; rcases v with e | _; exact e.elim; rfl
               to_back := rfl }
  right _ := { to   := fun | .inl a => a
               back := .inl
               back_to := by funext v; rcases v with _ | e; rfl; exact e.elim
               to_back := rfl }
-- #endregion

theorem sums_coherent : sums.Coherent where
  assoc_map _ _ _ := by funext v; rcases v with (_ | _) | _ <;> rfl
  left_map _ := by funext v; rcases v with e | _; exact e.elim; rfl
  right_map _ := by funext v; rcases v with _ | e; rfl; exact e.elim
  triangle _ _ := by funext v; rcases v with (_ | e) | _; rfl; exact e.elim; rfl
  pentagon _ _ _ _ := by funext v; rcases v with ((_ | _) | _) | _ <;> rfl

/-! ## Endofunctors with composition -/

variable {C : Type u} [Category.{u, v} C]

-- #region hcomp
/-- `hcomp β α` is the horizontal composite `β ⋆ α` of Lecture 9.2, here for endofunctors:
`β` acts on the outer functor, `α` on the inner one. -/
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
/-- The identity arrow, as an isomorphism. -/
def sameIso {D : Type u} [Category.{u, v} D] (A : D) : Iso A A where
  to   := 𝟙 A
  back := 𝟙 A
  back_to := Category.id_comp _
  to_back := Category.id_comp _

/-- Endofunctors of `C` with composition as tensor. All three isomorphisms are identities. -/
def endo (C : Type u) [Category.{u, v} C] : Tensor (Functor C C) where
  bi :=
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
  assoc H G F := sameIso (H.comp (G.comp F))
  left F  := sameIso F
  right F := sameIso F
-- #endregion

-- #region strict
/-- The laws of this tensor are equalities, by computation. -/
theorem comp_assoc (H G F : Functor C C) : (H.comp G).comp F = H.comp (G.comp F) := rfl
theorem id_comp (F : Functor C C) : (Functor.id C).comp F = F := rfl
theorem comp_id (F : Functor C C) : F.comp (Functor.id C) = F := rfl
-- #endregion

theorem endo_coherent : (endo C).Coherent where
  assoc_map {H H' G G' F F'} h g f := NatTrans.ext fun A => by
    show 𝟙 _ ⊚ ((h.app _ ⊚ H.map (g.app _)) ⊚ H.map (G.map (f.app A)))
       = (h.app _ ⊚ H.map (g.app _ ⊚ G.map (f.app A))) ⊚ 𝟙 _
    rw [Category.comp_id, Category.id_comp, H.map_comp, Category.assoc]
  left_map {F G} f := NatTrans.ext fun A => by
    show 𝟙 _ ⊚ (𝟙 _ ⊚ f.app A) = f.app A ⊚ 𝟙 _
    rw [Category.comp_id, Category.id_comp, Category.id_comp]
  right_map {F G} f := NatTrans.ext fun A => by
    show 𝟙 _ ⊚ (f.app A ⊚ F.map (𝟙 A)) = f.app A ⊚ 𝟙 _
    rw [Category.comp_id, Category.id_comp, F.map_id]; exact Category.comp_id _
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

/-! ## A monad is a monoid -/

-- #region whisker
/-- `β ⊗ id` is `βF`: use `β` on the outer layer, at the objects `F A`. -/
theorem ar_id_right {G G' : Functor C C} (β : NatTrans G G') (F : Functor C C) :
    (endo C).ar β (𝟙 F) = outside β F :=
  NatTrans.ext fun A => by
    show β.app (F.obj A) ⊚ G.map (𝟙 (F.obj A)) = β.app (F.obj A)
    rw [G.map_id]; exact Category.comp_id _

/-- `id ⊗ α` is `Gα`: use `α` inside the outer layer. -/
theorem ar_id_left (G : Functor C C) {F F' : Functor C C} (α : NatTrans F F') :
    (endo C).ar (𝟙 G) α = inside G α :=
  NatTrans.ext fun _ => Category.id_comp _
-- #endregion

-- #region sides
/-- The left side of each monoid law (and the right side of the first) in the notation of 10.1. -/
theorem assoc_l {T : Functor C C} (μ : NatTrans (T.comp T) T) :
    μ ⊚ (endo C).ar μ (𝟙 T) = μ.vcomp (outside μ T) :=
  congrArg μ.vcomp (ar_id_right μ T)

theorem assoc_r {T : Functor C C} (μ : NatTrans (T.comp T) T) :
    μ ⊚ (endo C).ar (𝟙 T) μ ⊚ ((endo C).assoc T T T).to = μ.vcomp (inside T μ) :=
  congrArg μ.vcomp ((Category.comp_id (Obj := Functor C C) _).trans (ar_id_left T μ))

theorem unit_l {T : Functor C C} (μ : NatTrans (T.comp T) T) (η : NatTrans (Functor.id C) T) :
    μ ⊚ (endo C).ar η (𝟙 T) = μ.vcomp (outside η T) :=
  congrArg μ.vcomp (ar_id_right η T)

theorem unit_r {T : Functor C C} (μ : NatTrans (T.comp T) T) (η : NatTrans (Functor.id C) T) :
    μ ⊚ (endo C).ar (𝟙 T) η = μ.vcomp (inside T η) :=
  congrArg μ.vcomp (ar_id_left T η)
-- #endregion

/-- Equal natural transformations have equal components. -/
theorem same_at {F G : Functor C C} {α β : NatTrans F G} (h : α = β) (A : C) :
    α.app A = β.app A := congrArg (fun n => n.app A) h

-- #region the-sentence
/-- From a monad to a monoid in the category of endofunctors … -/
def toMonoid {T : Functor C C} (M : MonadOn T) : MonoidObj (endo C) T where
  μ := M.μ
  η := M.η
  assoc := (assoc_l M.μ).trans (M.square.trans (assoc_r M.μ).symm)
  left  := (unit_l M.μ M.η).trans M.left_triangle
  right := (unit_r M.μ M.η).trans M.right_triangle

/-- … and back. The data are handed over unchanged in both directions. -/
def toMonad {T : Functor C C} (m : MonoidObj (endo C) T) : MonadOn T where
  μ := m.μ
  η := m.η
  assoc      := same_at ((assoc_l m.μ).symm.trans (m.assoc.trans (assoc_r m.μ)))
  left_unit  := same_at ((unit_l m.μ m.η).symm.trans m.left)
  right_unit := same_at ((unit_r m.μ m.η).symm.trans m.right)
-- #endregion

-- #region round-trips
theorem round_trip₁ {T : Functor C C} (M : MonadOn T) : toMonad (toMonoid M) = M := rfl
theorem round_trip₂ {T : Functor C C} (m : MonoidObj (endo C) T) : toMonoid (toMonad m) = m := rfl
-- #endregion

/-! ## Lists -/

-- #region list-monoid
/-- The functor `List`, with `List.map`. -/
def listF : Functor Type Type := L10_1.listMonad.functor

/-- The list monad of Lecture 10.1 is a monoid in the category of endofunctors. -/
def listMonoid : MonoidObj (endo Type) listF := toMonoid L10_1.listMonad.toMonadOn

example : listMonoid.μ.app Nat [[1, 2], [3]] = [1, 2, 3] := rfl
example : listMonoid.η.app Nat (5 : Nat) = [5] := rfl
-- #endregion

/-! ## The other tensor on endofunctors of types -/

-- #region with-pairs
/-- `(G × F) A = G A × F A`. The unit is constantly `Unit`. -/
def withPairs : Tensor (Functor Type Type) where
  bi :=
    { obj := fun P =>
        { obj := fun A => P.1.obj A × P.2.obj A
          map := fun f => cross (P.1.map f) (P.2.map f)
          map_id := fun A => by rw [P.1.map_id, P.2.map_id]; rfl
          map_comp := fun g f => by rw [P.1.map_comp, P.2.map_comp]; rfl }
      map := fun {P Q} p =>
        { app := fun A => cross (p.1.app A) (p.2.app A)
          naturality := fun {A B} f => funext fun v =>
            Prod.ext (congrFun (p.1.naturality f) v.1) (congrFun (p.2.naturality f) v.2) }
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  unit := L10_1.constF Unit
  assoc _ _ _ := { to   := { app := fun _ => alpha, naturality := fun _ => rfl }
                   back := { app := fun _ => fun (a, (b, x)) => ((a, b), x), naturality := fun _ => rfl }
                   back_to := rfl, to_back := rfl }
  left _  := { to   := { app := fun _ => lam, naturality := fun _ => rfl }
               back := { app := fun _ a => ((), a), naturality := fun _ => rfl }
               back_to := rfl, to_back := rfl }
  right _ := { to   := { app := fun _ => rho, naturality := fun _ => rfl }
               back := { app := fun _ a => (a, ()), naturality := fun _ => rfl }
               back_to := rfl, to_back := rfl }
-- #endregion

theorem withPairs_coherent : withPairs.Coherent where
  assoc_map _ _ _ := rfl
  left_map _ := rfl
  right_map _ := rfl
  triangle _ _ := rfl
  pentagon _ _ _ _ := rfl

end Cats.I.L10_2
