/-
Lecture 4.2: SOLUTIONS. Spoilers! Work in `Exercises.lean` first.
-/
import Cats.I.L4_2.Defs
namespace Cats.I.L4_2.Solutions
open Cats Cats.I.L2_1 Cats.I.L4_2
open Cats.I.L4_1 (Op NatLe IsTerminal)

universe u v
variable {Obj : Type u} [Category.{u, v} Obj]

-- #region epi_op_mono
theorem epi_op_mono {A B : Obj} (f : A ⟶ B) :
    Epi f ↔ Mono (opArrow f) := by
  constructor
  · intro h C g₁ g₂ e
    exact h C.unop g₁ g₂ e
  · intro h C g₁ g₂ e
    exact h ⟨C⟩ g₁ g₂ e
-- #endregion

-- #region pair_isProduct
theorem pair_isProduct (A B : Type) : IsProduct (pair A B) := by
  constructor
  · intro c'                       -- existence: here is the arrow
    exact ⟨fun x => (c'.p x, c'.q x), rfl, rfl⟩
  · intro c' m n hm hn             -- uniqueness: compare m and n at a point x
    funext x
    have h₁ : (m x).1 = (n x).1 := congrFun (hm.1.trans hn.1.symm) x
    have h₂ : (m x).2 = (n x).2 := congrFun (hm.2.trans hn.2.symm) x
    exact Prod.ext h₁ h₂           -- pairs with equal components are equal
-- #endregion

-- #region tooSmall_fails
theorem tooSmall_fails : ¬ HasMediators tooSmall := by
  intro h
  obtain ⟨m, _, hq⟩ := h (pair Int Bool)
  -- hq says: for every pair z, the constant `true` equals the second part of z
  have : true = false := congrFun hq (0, false)
  contradiction
-- #endregion

-- #region tooBig_fails
theorem tooBig_fails : ¬ MediatorsUnique tooBig := by
  intro h
  let m : Int × Bool → Int × Int × Bool := fun (x, b) => (x, 0, b)
  let n : Int × Bool → Int × Int × Bool := fun (x, b) => (x, 1, b)
  have mn : m = n := h (pair Int Bool) m n ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
  -- look at the redundant component
  have : (0 : Int) = 1 := congrArg (fun k => (k (0, true)).2.1) mn
  contradiction
-- #endregion

-- #region halves_isProduct
theorem halves_isProduct : IsProduct halves := by
  constructor
  · intro c'
    refine ⟨fun x => 2 * c'.p x + (if c'.q x then 0 else 1), ?_, ?_⟩
    · funext x
      show (2 * c'.p x + (if c'.q x then 0 else 1)) / 2 = c'.p x
      split <;> omega
    · funext x
      show ((2 * c'.p x + (if c'.q x then 0 else 1)) % 2 == 0) = c'.q x
      cases c'.q x <;> simp <;> omega
  · intro c' (m : c'.obj → Nat) (n : c'.obj → Nat) hm hn
    funext x
    have h₁ : m x / 2 = n x / 2 := congrFun (hm.1.trans hn.1.symm) x
    have h₂ : (m x % 2 == 0) = (n x % 2 == 0) := congrFun (hm.2.trans hn.2.symm) x
    have h₃ : m x % 2 = 0 ↔ n x % 2 = 0 := by
      rw [← beq_iff_eq, h₂, beq_iff_eq]
    omega                          -- same half, same parity: same number
-- #endregion

-- #region self_mediator
theorem self_mediator {A B : Obj} (c : Candidate A B) (hc : IsProduct c)
    (k : c.obj ⟶ c.obj) (hk : Factorises c c k) : k = 𝟙 c.obj :=
  hc.2 c k (𝟙 c.obj) hk ⟨Category.comp_id c.p, Category.comp_id c.q⟩
-- #endregion

-- #region product_unique
theorem product_unique {A B : Obj} (c d : Candidate A B)
    (hc : IsProduct c) (hd : IsProduct d) :
    ∃ m : c.obj ⟶ d.obj, Factorises c d m ∧ IsIso m ∧
      ∀ m' : c.obj ⟶ d.obj, Factorises c d m' → m' = m := by
  obtain ⟨m, mp, mq⟩ := hd.1 c      -- d is a product: an arrow c → d
  obtain ⟨n, np, nq⟩ := hc.1 d      -- c is a product: an arrow d → c
  refine ⟨m, ⟨mp, mq⟩, ⟨n, ?_, ?_⟩, fun m' h => hd.2 c m' m h ⟨mp, mq⟩⟩
  · apply self_mediator c hc        -- n ∘ m factorises c through itself
    constructor
    · rw [← Category.assoc, np, mp]
    · rw [← Category.assoc, nq, mq]
  · apply self_mediator d hd        -- and m ∘ n does so for d
    constructor
    · rw [← Category.assoc, mp, np]
    · rw [← Category.assoc, mq, nq]
-- #endregion

-- #region swap_isProduct
theorem swap_isProduct {A B : Obj} (c : Candidate A B) (hc : IsProduct c) :
    IsProduct (⟨c.obj, c.q, c.p⟩ : Candidate B A) := by
  constructor
  · intro c'
    obtain ⟨m, mp, mq⟩ := hc.1 ⟨c'.obj, c'.q, c'.p⟩
    exact ⟨m, mq, mp⟩
  · intro c' m n hm hn
    exact hc.2 ⟨c'.obj, c'.q, c'.p⟩ m n ⟨hm.2, hm.1⟩ ⟨hn.2, hn.1⟩
-- #endregion

-- #region unit_isProduct
theorem unit_isProduct {A T : Obj} (hT : IsTerminal T) (t : A ⟶ T) :
    IsProduct (⟨A, 𝟙 A, t⟩ : Candidate A T) := by
  constructor
  · intro c'
    refine ⟨c'.p, Category.id_comp c'.p, ?_⟩
    exact hT.unique c'.obj _ _         -- two arrows into T are equal
  · intro c' m n hm hn
    calc m = 𝟙 A ⊚ m := (Category.id_comp m).symm
      _    = c'.p    := hm.1
      _    = 𝟙 A ⊚ n := hn.1.symm
      _    = n       := Category.id_comp n
-- #endregion

-- #region fusion
theorem fusion {A B X Y : Obj} (c : Candidate A B) (hc : IsProduct c)
    (f : X ⟶ A) (g : X ⟶ B) (h : Y ⟶ X)
    (m : X ⟶ c.obj) (hm : Factorises ⟨X, f, g⟩ c m)
    (n : Y ⟶ c.obj) (hn : Factorises ⟨Y, f ⊚ h, g ⊚ h⟩ c n) :
    m ⊚ h = n := by
  apply hc.2 ⟨Y, f ⊚ h, g ⊚ h⟩ (m ⊚ h) n ?_ hn
  constructor
  · show c.p ⊚ (m ⊚ h) = f ⊚ h
    rw [← Category.assoc, hm.1]
  · show c.q ⊚ (m ⊚ h) = g ⊚ h
    rw [← Category.assoc, hm.2]
-- #endregion

-- #region minimum_isProduct
theorem minimum_isProduct (a b : NatLe) : IsProduct (minimum a b) := by
  constructor
  · intro c'
    exact ⟨⟨Nat.le_min.mpr ⟨c'.p.down, c'.q.down⟩⟩, rfl, rfl⟩
  · intro c' m n _ _
    obtain ⟨_⟩ := m                 -- open both boxes: two proofs of the same fact
    obtain ⟨_⟩ := n
    rfl
-- #endregion

end Cats.I.L4_2.Solutions
