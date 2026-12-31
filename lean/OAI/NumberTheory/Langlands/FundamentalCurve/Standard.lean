module

public import OAI.NumberTheory.Langlands.FundamentalCurve.AlignmentSpectrum
public import OAI.NumberTheory.Langlands.MotionSpectrum
public import OAI.NumberTheory.Langlands.FundamentalCurve.Extension.Stability
public import OAI.NumberTheory.Langlands.ED.Standard
import OAI.NumberTheory.Langlands.FundamentalCurve.AttainmentAPI.Attainment
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveHeightSpectrum.Spectrum
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveMotionSpectrum.MotionSpectrum
import OAI.NumberTheory.Langlands.FundamentalCurve.Extension.StabilityAPI.Stability

/-! Standard ED instances of alignment spectrum and stability theorems. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open scoped ED.Standard

public theorem HaveMotionSpectrum.standard : HaveMotionSpectrum := by
  let := AttainmentAPI.standard
  exact HaveMotionSpectrum.proved

public theorem HaveHeightSpectrum.standard : HaveHeightSpectrum := by
  let := AttainmentAPI.standard
  exact HaveHeightSpectrum.proved

public theorem Extension.StabilityAPI.standard : Extension.StabilityAPI := by
  let := HaveMotionSpectrum.standard
  exact Extension.StabilityAPI.proved

end OAI.NumberTheory.Langlands.FundamentalCurve

public section

namespace OAI.NumberTheory.Langlands.ED.Standard

open FundamentalCurve

attribute [scoped instance] HaveHeightSpectrum.standard HaveMotionSpectrum.standard
end OAI.NumberTheory.Langlands.ED.Standard
