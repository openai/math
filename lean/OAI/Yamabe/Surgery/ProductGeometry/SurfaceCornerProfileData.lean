module

public import OAI.Yamabe.Surgery.ProductGeometry.SurfaceProfileData
public import OAI.Yamabe.Surgery.ToricCorner.ExceptionalProfile

namespace OAI

@[expose] public section
noncomputable section

namespace Yamabe.Surgery.ProductGeometry

/-- Pinched collar at scale `s`, coinciding with a cusp above the pin. -/
def pinchedCollar (s p : ℝ) : SurfaceCalibration (ℝ×ℝ) :=
    profile (ToricCorner.ExceptionalProfile.U s) (ToricCorner.ExceptionalProfile.V s) p

end Yamabe.Surgery.ProductGeometry

end

end

end OAI
