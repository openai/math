module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Rates
import OAI.NumberTheory.Langlands.FundamentalCurve.RatesProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ModesClosure

/-! # Comparing prices -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve

public theorem RatesAPI.proof : RatesAPI := by
  let := _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.modesTheory.{0}
  apply RatesAPI.of_unique
  intro G _ _ _ _ _ s j E E' h h' f
  rw [h.eq_spectralEnergy f.signal.isSignal f.signal.nonneg,
    h'.eq_spectralEnergy f.signal.isSignal f.signal.nonneg]

end OAI.NumberTheory.Langlands.FundamentalCurve
