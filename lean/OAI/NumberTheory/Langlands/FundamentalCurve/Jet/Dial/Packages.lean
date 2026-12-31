module

public import OAI.NumberTheory.Langlands.Mor.QuotIsoRank
import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
# Packing over a pair of projections

A left projection f and right projection g support a rank count if every
cut costs at most the sum of costs of the projections. This is sufficient
to do "componentwise" rank arithmetic on packed triples (those where we
know containment on projection and the total costs agree).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial

open scoped Ac

variable {C : Ac} [Abel C] {X Y Z : C}
  [Ranked (Sb X)] [Ranked (Sb Y)] [Ranked (Sb Z)]

/-- Rank can be charged to left+right ranks. -/
def Packing (f : Mor X Y) (g : Mor X Z) : Prop :=
  ∀ ⦃x y z⦄, f.push x ≤ y → g.push x ≤ z → rk x ≤ rk y + rk z

structure Packed (f : Mor X Y) (g : Mor X Z) (x y z) : Prop where
  left : f.push x ≤ y
  right : g.push x ≤ z
  rank : rk x = rk y + rk z

namespace Packing

variable {f : Mor X Y} {g : Mor X Z}

theorem of_ker (F : f.GapAdj) (G : g.GapAdj) (k : f.ker ⊓ g.ker = ⊥)
    (bx : rk (⊥ : Sb X) = 0) (by' : rk (⊥ : Sb Y) = 0) (bz : rk (⊥ : Sb Z) = 0) :
    Packing f g := by
  intro x y z l r
  have r' := (g.push_mono (inf_le_left (b := f.ker))).trans r
  have a := F x ⊥
  have b := G (x ⊓ f.ker) ⊥
  rw [gap, inf_bot_eq, by', sub_zero, Mor.pull_bot, gap] at a
  rw [gap, inf_bot_eq, bz, Mor.pull_bot, gap, inf_assoc, k, inf_bot_eq, bx] at b
  linarith only [rk_mono l, rk_mono r', a, b]

variable (p : Packing f g)
include p

theorem gap_add {x y z x' y' z'} (h : Packed f g x y z) (h' : Packed f g x' y' z') :
    gap x x' = gap y y' + gap z z' := by
  apply le_antisymm
  · have a : rk (x ⊔ x') ≤ rk (y ⊔ y') + rk (z ⊔ z') := by
      apply p
      · rw [Mor.push_sup]; exact sup_le_sup h.left h'.left
      · rw [Mor.push_sup]; exact sup_le_sup h.right h'.right
    rw [gap_eq, gap_eq, gap_eq, h'.rank]
    linarith only [a]
  · have a : rk (x ⊓ x') ≤ rk (y ⊓ y') + rk (z ⊓ z') :=
      p (le_inf ((f.push_mono inf_le_left).trans h.left) ((f.push_mono inf_le_right).trans h'.left))
        (le_inf ((g.push_mono inf_le_left).trans h.right) ((g.push_mono inf_le_right).trans h'.right))
    rw [gap, gap, gap, h.rank]
    linarith only [a]

theorem rank_sup {x y z x' y' z'} (h : Packed f g x y z) (h' : Packed f g x' y' z') :
    rk (x ⊔ x') = rk (y ⊔ y') + rk (z ⊔ z') := by
  have a := p.gap_add h h'
  rw [gap_eq, gap_eq, gap_eq, h'.rank] at a
  linarith only [a]

end Packing

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial
