module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.Freq

/-!
# Integrality of the modes

Only this consequence of the real multiplicity calculation (P2) is needed
to obtain continuation of the L-functions, not yet the harmonic representation itself.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Wave

/-- Each atom has integer mass in multiplicity normalization. -/
class Integral (K : Type*) [Group K] [TopologicalSpace K] [MeasurableSpace K]
    [Wave K] : Prop where
  exists_nat (ρ : UDual K) (t : ℝ) : ∃ n : ℕ, freq ρ {t} = n

end OAI.NumberTheory.Langlands.FundamentalCurve.Wave
