module

public import OAI.NumberTheory.Langlands.Tensor.SpectrumAPI
import OAI.NumberTheory.Langlands.Tensor.Spectrum.Approximate
import OAI.NumberTheory.Langlands.Tensor.Compare
import OAI.NumberTheory.Langlands.Tensor.GaugeClosure

namespace OAI.NumberTheory.Langlands.Tensor

attribute [local instance] upgradeAPI

public theorem spectrumAPI : SpectrumAPI where
  ordinary_rules := ordinary_rules
  respects_ordinary h := h.respectsOrdinary
  isCompact_spectrum _ _ _ _ _ _ := Price.compactSpectrum _
  compare_asymptotic hR _ hw _ _ hy := hR.asymptotic_proof hy hw
  compare_strict hR _ hw _ _ hy := hR.strict_proof hy hw
  approximate := by
    intro X K _ _ _ w hw ι _
    have : CompactSpace (spectrum X K w) :=
      isCompact_iff_compactSpace.mp (Price.compactSpectrum _)
    exact Spectrum.approximate hw

end OAI.NumberTheory.Langlands.Tensor
