module

public import OAI.Yamabe.Monopole.CalibrationConditions
public import OAI.Yamabe.Monopole.DefectDefs
import OAI.Yamabe.Monopole.UniformCurrentBounds

namespace OAI

public section

namespace Yamabe.Monopole.Defect

theorem exists_estimates {k : Calibration.Coefficients} (hk : k.CalibrationConditions)
    {L : ℝ} (hL : k.lowerThreshold ≤ L) (M : ℝ) :
    ∃ C, 1 ≤ C ∧ Estimates k L M C :=
  PointwiseIdentity.exists_estimates hk hL M

end Yamabe.Monopole.Defect

end

end OAI
