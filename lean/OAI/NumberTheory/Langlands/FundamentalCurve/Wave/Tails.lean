module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.On
public import OAI.NumberTheory.Langlands.LieQuotient.Quotient
public import OAI.NumberTheory.Langlands.TimeGroup.LogTail

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Wave

variable (K : Type*) [Group K] [TopologicalSpace K] [MeasurableSpace K] [Wave K]

/-- Logarithmic tails at every Lie level. -/
class Tails : Prop where
  bound (q : LieQuotient K) : TimeGroup.LogTail (omegaOn q.proj)

end OAI.NumberTheory.Langlands.FundamentalCurve.Wave
