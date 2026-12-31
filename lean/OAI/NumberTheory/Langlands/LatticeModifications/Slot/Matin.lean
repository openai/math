module

public import OAI.CategoryTheory.Langlands.Reduction
public import OAI.NumberTheory.Langlands.GenericTensor
public import OAI.NumberTheory.Langlands.TensorSb
public import OAI.NumberTheory.Langlands.LengthRanked
public import OAI.NumberTheory.Langlands.Cyc.Disk

/-!
# Slot backgrounds
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Slot

open CategoryTheory.Langlands

open scoped Ac
open Cyc

variable {p : ℕ} [Fact p.Prime]
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [GenericKit.{0}] [LocalCore C] [SemTensor C] [TailTensor C]

variable (p C) in
/-- An allowable family of backgrounds. -/
structure Diary where
  admits (Z : FB C) (b : K p → Sb (gen C Z)) : Prop

/-- Probe a target by adding it to the join of a fixed and a moving term,
after amplification and placement in the ambient register. -/
structure Glass (d : Diary p C) (V : FB C) where
  Q : FB C
  pos : 0 < len (FG C) (gen C Q)
  Z : FB C
  f : Mor (V ⊗ₒ Q) Z
  a : Sb (gen C Z)
  b : K p → Sb (gen C Z)
  admitted : d.admits Z b

namespace Glass

variable {d : Diary p C} {V : FB C} (g : Glass d V)

abbrev amp := len (FG C) (gen C g.Q)

def union (z : K p) := g.a ⊔ g.b z

def bg (z : K p) (t : ℝ) := genRed t g.a ⊔ genRed t (g.b z)

def cost (z : K p) (t : ℝ) (W : Sb (win t V)) : ℝ :=
  rk (g.bg z t ⊔ ((win t).map g.f).push (W.tensor (⊤ : Sb (win t g.Q))))

def screen (z : K p) := ((gen C).map g.f).pull (g.union z)

structure Sharp (y : ℤ → Sb (gen C V)) (ε : ℝ) : Prop where
  flat (j) : rk (g.union (base p j)) = rk (g.union (base p 0))
  focused (j) :
    dist (g.screen (base p j)) ((y j).tensor (⊤ : Sb (gen C g.Q))) ≤ ε * g.amp
  jump : ∀ η > 0, ∃ D > 0,
    ∀ (j : ℤ) (z), Good z → ∀ t > 0, Contact (D * t) z (base p j) →
      dist (genRed t (g.b z)) (genRed t (g.b (base p j))) ≤ η * t

end Glass

/-- The target admits sharp probes. -/
def Matin (d : Diary p C) {V : FB C} (y : ℤ → Sb (gen C V)) : Prop :=
  ∀ ε > 0, ∃ g : Glass d V, g.Sharp y ε

end OAI.NumberTheory.Langlands.LatticeModifications.Slot
