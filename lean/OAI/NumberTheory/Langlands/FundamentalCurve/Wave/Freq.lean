module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.Defs
public import OAI.NumberTheory.Langlands.CompactURep

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Wave

open _root_.MeasureTheory

variable {K : Type*} [Group K] [TopologicalSpace K] [MeasurableSpace K] [Wave K]

/-- Frequency measure, `dZ_ρ` in (9.1.1), with multiplicity normalization.
The spectral term for wave tests `h(x) χ_ρ(k)` is the integral against this
measure of the **positive** angular transform of `h`. Thus, for the left
action on the harmonic space, mass at `t` corresponds to time factor `e^(-itx)`. -/
def freq (ρ : UDual K) : Measure ℝ :=
  freqRaw ρ.char

end OAI.NumberTheory.Langlands.FundamentalCurve.Wave
