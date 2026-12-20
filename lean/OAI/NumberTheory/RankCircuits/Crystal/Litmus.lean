module
public import OAI.NumberTheory.RankCircuits.Archive.Frequency
public import OAI.NumberTheory.RankCircuits.XTrop.Residue

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Igneous
open NSA

open ScaleSeq Growth

/-- Prime-local coupon accuracy (p-adic digits). -/
def sealDepth := hnceil (100 * wickRatio^2 * pencilWidth)

@[trop_trigger hnatCast]
lemma sealDepth_window :
    100 * wickRatio^2 * pencilWidth ≤ sealDepth ∧
    (sealDepth : ℝˢ) ≤ 101 * wickRatio^2 * pencilWidth := by
  unfold sealDepth
  xrtrop +cash

/-- Prime-local coupon price ceiling (not divided by n). -/
@[trop_unfold] def sealCost :=
  pencilWidth * wickRatio * hsqrt wickRatio * Q 2000

end OAI.NumberTheory.RankCircuits.Igneous
