module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.RankTwo

@[expose] public section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.RankTwoMonodromy

/-- Lemma G.10, with the setup available and with gauge provided. -/
def RankTwoTransport : Prop :=
  OriginalSpaceLaws ∧ (∀ [Digit], Vec.Matches Vec.gauge) ∧ Transport

end OAI.NumberTheory.Transcendence.PeriodBounds.RankTwoMonodromy
