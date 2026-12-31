module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.PrimeSlit
import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon.OrbitClosure

/-!
# Slit laws
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw

public theorem realSlitLaw : RealSlitLaw := by
  exact Horizon.slit

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw
