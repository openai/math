module

public import OAI.NumberTheory.Langlands.Tensor.ReductionAPI
public import OAI.NumberTheory.Langlands.Tensor.GapBlowupAPI.Blowup
import OAI.NumberTheory.Langlands.Tensor.ReductionProof
import OAI.NumberTheory.Langlands.Tensor.PlacementClosure

/-! # Closure for Reduction -/

public section
namespace OAI.NumberTheory.Langlands.Tensor

theorem reductionAPI : ReductionAPI := @proveReductionAPI placementAPI

theorem gapBlowupAPI : GapBlowupAPI := proveGapBlowupAPI

end OAI.NumberTheory.Langlands.Tensor
