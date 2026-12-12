module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.ModelComparison.MeasurementComparison
public import OAI.NumberTheory.Transcendence.PadicSchanuel.ModelComparison.ApproximateComparisons
public import OAI.NumberTheory.Transcendence.PadicSchanuel.Sampling.CouplingStatement
public import OAI.NumberTheory.Transcendence.PadicSchanuel.MetricComparison.ReflectionPrinciple
public import OAI.NumberTheory.Transcendence.PadicSchanuel.LatticeGeometry.Comparison
public import OAI.NumberTheory.Transcendence.PadicSchanuel.CalibratedStage
public import OAI.NumberTheory.Transcendence.PadicSchanuel.FlagConstruction.Statement
public import OAI.NumberTheory.Transcendence.PadicSchanuel.Calibration.TransportAvailability
import OAI.NumberTheory.Transcendence.PadicSchanuel.ModelComparison.TransportComparisons

/-!
# Realization of the measurement comparison

Build the two measurements from the calibrated operators and apply the four-point bound.
-/

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.ModelComparison
open OAI.NumberTheory.Transcendence.Schanuel OAI.NumberTheory.Transcendence.Schanuel.Calibration Pairing MatrixModels MetricComparison

public theorem ComparisonRealization.of_approximationLimit
    [Recenter.Laws] [HasMatrixPermutationModels] [HasSubmoduleCharts] [KummerComparison.SplitTateInitialization]
    (draw : Sampling.CoupledSelections)
    [DistanceComparisonExistence] (process : LatticeGeometry.HasExpressionDistanceComparison)
    (onstage : CalibratedStageExistence)
    (display : Calibration.HasSimultaneousMarkings)
    (launch : FlagConstruction)
    (pass : Calibration.HasPathTransport)
    (refract : ApproximationImpliesBalance) : ComparisonRealization := by
  intro _ _ p n L _ _ ne D z t tc P u v tight conic source B d g
  obtain ⟨E, send⟩ := launch g
  let j := P.job d.d

  -- Measure, retaining backstage equipment.
  let rider : MeasurementStage.Rider j := fun f _ w H =>
    ComplexPoints.AvoidsSmallExceptions f ∧ Sampling.HasCoupledSelection u j f Key ∧
      ∀ P s θ, ExpressionDistanceComparison P w s θ → DistanceComparison P H s θ
  have calib : ∃ (f : SelectedScales j.plan) (O : StateFamily f),
      (∀ i s, Nonempty (O i s).Kit) ∧ ∀ w, ∃ H, rider f O w H := by
    obtain ⟨f, foc, easy, ready, lights⟩ := draw p u v tight conic j source Key
    obtain ⟨O, kit, coat⟩ := DistanceComparisonExistence.exists_comparison f foc ready
    exact ⟨f, O, kit, fun w => (coat w).imp (fun _ h => ⟨easy, lights, h⟩)⟩
  obtain ⟨s, b, hs, _, easy, lights, coat⟩ := onstage j rider calib (E + 10 * d.R) 0

  -- Finalize scene parameters and permits.
  obtain ⟨l⟩ := display ne g.preset s u easy lights
  obtain ⟨tame, land⟩ := send s hs.ge l.sprite
  refine ⟨s, ⟨⟨cam g l hs.ge tame, fun α => ?_⟩⟩⟩

  -- Refract.
  have whirl : Spinnable (l.charge α).permit := fun r =>
    (l.charge α).permit_same_perm r (.of_forall fun _ => .of_forall fun _ => rfl)
  refine refract b _ _ whirl
    (coat (l.charge α).permit () l.screen.θ (process (l.charge α))) _ _ _ ?_

  -- FlagConstruction at given accuracy.
  intro U hU ε he
  obtain ⟨w, y, landing, hm⟩ := land l.logs l.drift b U _ hU (half_pos he)
  obtain ⟨passage⟩ := pass ne g l y landing.thin hm α
  exact preview g l hs.ge tame he landing passage

end OAI.NumberTheory.Transcendence.PadicSchanuel.ModelComparison
