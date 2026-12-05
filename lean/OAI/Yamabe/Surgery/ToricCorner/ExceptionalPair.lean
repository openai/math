module

public import OAI.Yamabe.Surgery.ToricCorner.ExceptionalProfile
public import OAI.Yamabe.Surgery.ToricCorner.FormsBasic

namespace OAI

public noncomputable section

namespace Yamabe.Surgery.ToricCorner

open scoped Matrix

/-- Static product pin in unsheared exceptional sectors. -/
@[expose] def pairPinchedCollar (s : ℝ) (p : Vec) : MetricCoefficients :=
  MetricCoefficients.pack !![ExceptionalProfile.U s (p 0), 0; 0, ExceptionalProfile.U s (p 1)]
    (ExceptionalProfile.V s (p 0) + ExceptionalProfile.V s (p 1))

end Yamabe.Surgery.ToricCorner

end

end OAI
