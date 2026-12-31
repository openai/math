module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.Consequences
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.WaveSpec
import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.TraceFinish
import OAI.NumberTheory.Langlands.FrequencyBound.FrequencyBasic

/-! All-tests trace theorem assuming P1 wave theory. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Wave

open ArithmeticIntersections

public theorem traceAPI_of_waveTheory [WaveTheory.{0}] : TraceAPI := by
  have : TraceInput := {
    ext h k e := WaveTheory.dist_ext h k (fun ρ _ ↦ e ρ)
    atoms h _ hd hc := by
      simpa only [Complex.real_smul] using h.integral_eq_tsum (h.integrable_angFT hd hc)
  }
  exact traceAPI_of_input

end OAI.NumberTheory.Langlands.FundamentalCurve.Wave
