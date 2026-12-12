module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.OriginalSpaces
public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.TwoSwap
import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.Proof.Realization
import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.Proof.Unpacking

/-!
# Assembly step: the arena
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

theorem originalSpaceLaws_holds [InterpolationSystem] [NegligiblePermutation] [SurfaceEnergy.Spring.{1,1}] [SurfaceEnergy.SweepEstimates.{0,1}]
    [Arena.Facts] [TwoSwap] :
    OriginalSpaceLaws where
  registry F _ _ := by
    obtain ⟨r,h⟩ := F.record_ready
    exact ⟨r.completeRegistry h⟩

end OAI.NumberTheory.Transcendence.PeriodBounds
