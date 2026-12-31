module

public import OAI.NumberTheory.Langlands.Tensor.Minimax
import OAI.NumberTheory.Langlands.Tensor.Calibration
import OAI.NumberTheory.Langlands.Tensor.WidthClosure
import OAI.NumberTheory.Langlands.Tensor.PlacementClosure
import OAI.NumberTheory.Langlands.Tensor.EnvelopeClosure

/-! # Closure for Calibration -/

namespace OAI.NumberTheory.Langlands.Tensor

public theorem calibrationAPI : CalibrationAPI where
  hasLaws_of_height := by
    intro K _ _ X _ _ _ H h hg hh
    have := envelopeAPI
    have := widthAPI
    have := placementAPI
    have := singleWitnessAPI
    intro I v
    exact h.singleWitness_iff.mp (Calibration.single h hg hh) v

end OAI.NumberTheory.Langlands.Tensor
