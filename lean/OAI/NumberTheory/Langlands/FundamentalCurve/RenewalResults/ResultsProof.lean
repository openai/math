module

public import OAI.NumberTheory.Langlands.FundamentalCurve.RenewalResults
public import OAI.NumberTheory.Langlands.BallroomSetup

/-! # Renewal Results from the APIs -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections ED

public theorem RenewalResults.of_api
    [Division] [DanceFloorAPI] [HeightAPI] [SetupPricesAPI] [BesselAPI]
    [FixedAPI] [SaturationAPI] [ParadeAPI] [PennantAPI] [ParadeLiftAPI]
    [RunnerAPI] [VerticalAPI] :
    RenewalResults where
  runner := inferInstance
  vertical := inferInstance
  parade := inferInstance
  pennant := inferInstance
  horizontal := inferInstance
  fixed := inferInstance
  saturation := inferInstance
  bessel h hs := {
    floor := h.floor
    law := fun c => (h.ballroom hs c).law
    prices := h.prices
    estimate := by
      intro c f hf
      exact besselReport h.prices hf ((BesselAPI.claims h hs).bessel c hf)
  }

end OAI.NumberTheory.Langlands.FundamentalCurve
