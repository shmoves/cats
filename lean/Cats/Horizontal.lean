/-
Horizontal composition and whiskering between any categories. Shared by part III.
Part I had them for endofunctors only: `inside`, `outside` (10.1) and `hcomp` (10.2).
-/
import Cats.NatTrans
namespace Cats

universe u₁ v₁ u₂ v₂ u₃ v₃

variable {C : Type u₁} [Category.{u₁, v₁} C] {D : Type u₂} [Category.{u₂, v₂} D]
  {E : Type u₃} [Category.{u₃, v₃} E]

-- #region whisker-left
/-- `G ⋆ α`: the functor on the left *lifts* the component of `α`. -/
def whiskerLeft (G : Functor D E) {F F' : Functor C D} (α : NatTrans F F') :
    NatTrans (G.comp F) (G.comp F') where
  app a := G.map (α.app a)
  naturality f := by
    show G.map (F'.map f) ⊚ G.map (α.app _) = G.map (α.app _) ⊚ G.map (F.map f)
    rw [← G.map_comp, ← G.map_comp, α.naturality]
-- #endregion

-- #region whisker-right
/-- `β ⋆ F`: the functor on the right *shifts* the place where `β` is taken. -/
def whiskerRight {G G' : Functor D E} (β : NatTrans G G') (F : Functor C D) :
    NatTrans (G.comp F) (G'.comp F) where
  app a := β.app (F.obj a)
  naturality f := β.naturality (F.map f)
-- #endregion

-- #region hcomp
/-- `β ⋆ α`: first `α` inside `G`, then `β`. -/
def NatTrans.hcomp {G G' : Functor D E} {F F' : Functor C D} (β : NatTrans G G') (α : NatTrans F F') :
    NatTrans (G.comp F) (G'.comp F') :=
  (whiskerRight β F').vcomp (whiskerLeft G α)
-- #endregion

-- #region slide
/-- The other order gives the same: `β` may slide below or above `α`. -/
theorem slide {G G' : Functor D E} {F F' : Functor C D} (β : NatTrans G G') (α : NatTrans F F') :
    (whiskerRight β F').vcomp (whiskerLeft G α) = (whiskerLeft G' α).vcomp (whiskerRight β F) :=
  NatTrans.ext fun a => (β.naturality (α.app a)).symm
-- #endregion

-- #region interchange
theorem interchange {G G' G'' : Functor D E} {F F' F'' : Functor C D}
    (β' : NatTrans G' G'') (β : NatTrans G G') (α' : NatTrans F' F'') (α : NatTrans F F') :
    (β'.hcomp α').vcomp (β.hcomp α) = (β'.vcomp β).hcomp (α'.vcomp α) :=
  NatTrans.ext fun a => by
    show (β'.app (F''.obj a) ⊚ G'.map (α'.app a)) ⊚ (β.app (F'.obj a) ⊚ G.map (α.app a))
       = (β'.app (F''.obj a) ⊚ β.app (F''.obj a)) ⊚ G.map (α'.app a ⊚ α.app a)
    rw [Category.assoc, ← Category.assoc (G'.map _), β.naturality, G.map_comp]
    simp only [Category.assoc]
-- #endregion

end Cats
