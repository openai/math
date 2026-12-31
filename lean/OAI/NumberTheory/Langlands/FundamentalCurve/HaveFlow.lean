module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.MassLaws
public import OAI.NumberTheory.Langlands.FlowLaws
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.Realizes
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.Laws

/-!
# Flow theorem for any harmonic representation realizing the wave
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open Wave

/-- Generic part of P2's flow theorem. Gives the degree-frequency multiplicities
and self-adjoint generator/discreteness/trace laws on field flows with coefficients,
on input of a realization of the absolute wave multiplicities. -/
class HaveFlow : Prop where
  mass {K : Type} [Group K] [TopologicalSpace K] [MeasurableSpace K]
      [Wave K] [IsTopologicalGroup K] [CompactSpace K]
      (H : Harmonic K) [Realizes H.toHilbRep] : MassLaws H
  flow {K : Type} [Group K] [TopologicalSpace K] [MeasurableSpace K]
      [Wave K] [IsTopologicalGroup K] [CompactSpace K] [T2Space K]
      [BorelSpace K] [SecondCountableTopology K]
      [Laws K]
      (H : Harmonic K) [Realizes H.toHilbRep] : FlowLaws H

attribute [instance] HaveFlow.mass HaveFlow.flow

end OAI.NumberTheory.Langlands.FundamentalCurve
