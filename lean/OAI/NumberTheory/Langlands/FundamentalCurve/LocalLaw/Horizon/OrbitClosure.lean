module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon.Law
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.SlitLaws
import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon.Slit
import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon.RigidityClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon.FocusClosure
import OAI.NumberTheory.Langlands.SU2.Lie

/-!
# Archimedean abstract slit laws
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon

public theorem orbitTheorem : OrbitTheorem := by
  exact orbit_if focus rigidity

public theorem slit : RealSlitLaw := by
  exact slit_of_orbit orbitTheorem

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon
