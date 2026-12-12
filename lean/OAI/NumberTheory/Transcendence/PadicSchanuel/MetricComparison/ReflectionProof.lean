module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.MetricComparison.ReflectionPrinciple
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.TensorBound
public import OAI.NumberTheory.Transcendence.Schanuel.ExteriorCost.Switch

import OAI.NumberTheory.Transcendence.PadicSchanuel.MetricComparison.OperatorReflection
import all OAI.NumberTheory.Transcendence.Schanuel.Calibration.Construction
import all OAI.NumberTheory.Transcendence.Schanuel.Pairing.Detection

/-!
# Constructing the distance comparison

The calibration of complex Schanuel supplies the thermal systems and dyadic pairing used to extend the expression-level comparison.
-/

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.MetricComparison

open OAI.NumberTheory.Transcendence.Schanuel
open Presentation Circuit Pairing GHZ

public theorem DistanceComparisonExistence.of_dyadic_pairing
    [Sound] [HasCellAction] [Stabilize.{1,1}] [Disk.HasSystem] [HasInterchange] (mp : ExteriorCost.MidpointBound) :
    DistanceComparisonExistence where
  exists_comparison f hf r := by
    let T : ∀ i s, System (f.env i s) := fun i s =>
      Classical.choice (show Nonempty _ from r i s)
    refine ⟨canonical f T, fun i s => OAI.NumberTheory.Transcendence.Schanuel.Calibration.CalibrationExists.equipped mp (T i s), fun w => ?_⟩
    exact ⟨_, fun _ _ _ => of_dyadic_pairs (seats T) hf (pairsDyadic T w hf)⟩

end OAI.NumberTheory.Transcendence.PadicSchanuel.MetricComparison
