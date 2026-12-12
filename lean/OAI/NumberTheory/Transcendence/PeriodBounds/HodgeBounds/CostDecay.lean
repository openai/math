module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.LoopConstruction
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ModeEstimates.Drive

/-! Rate handoff for the balance argument. -/

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ShearCalibration

public theorem negativeDrift_holds : NegativeDrift := by
  intro F h η pos n w
  simpa only [div_one] using! ModeEstimates.fuelDecay h pos n F w zero_lt_one

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ShearCalibration
