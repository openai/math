module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Weather

/-! # Closure seam for Weather -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith

class Forecast : Prop extends IntervalAPI, CampBudget where
  totalKit (R : Arith) : TotalKit R
  law {R : Arith} [Ambient R] {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    {l : t.Label G} {s : Sample P G} :
    SlotSetup l s → (∀ f, l.Regular f → Jet.Firm l f) → Weather l s

theorem forecast [KernelAPI] [OptimizationAPI] [Jet.ExtendedDegreeAPI] [SlotJetAPI]
    [ResolutionAPI false] [RegularResolutionAPI] [BasedTestAPI] [BasedLiftAPI false]
    [CampBudget] [IntervalAPI] (tk : ∀ R, TotalKit R) : Forecast where
  totalKit := tk
  law := SlotSetup.weather

end OAI.NumberTheory.Langlands.FundamentalCurve
