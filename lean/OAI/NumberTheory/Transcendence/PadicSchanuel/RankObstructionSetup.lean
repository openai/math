module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.TestMeasurements
public import OAI.NumberTheory.Transcendence.PadicSchanuel.ModelComparison.MeasurementComparison

/-!
# Realization of the rank obstruction

The calibrated comparison supplies a stage and its measurement inequality for the prescribed rank tests.
-/

@[expose] public noncomputable section

open OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

namespace OAI.NumberTheory.Transcendence.PadicSchanuel
open OAI.NumberTheory.Transcendence.PeriodRelations OAI.NumberTheory.Transcendence.Schanuel OAI.Analysis ModelComparison Calibration Tensor.Flat ThermalPrice OAI.NumberTheory.Transcendence.Schanuel.Growth

def RankObstructionSetup : Prop :=
  ∀ [StateSpace.Facts] [HasFullValueGroup] {p n L : ℕ} [Fact p.Prime] [Fact L.Prime], L ≠ p →
    ∀ {D : IntegralScale} {z : Fin n → ℂ_[p]} {t : ℂ_[p]} {tc : ℂ}
      (P : Packet D.clock z t tc L)
      (u : LocalPriceExtension p) (v : Profile),
      v.Tight → Score.Conic v → (∀ m, PlaceComparison.HasLocalCouplings u v (P.μ m)) →
      ∀ {B : Calibration.Base P} (w d R : ℕ) (hd : 0 < d) (hdR : d < R),
      let r := P.filteredTests w d R hd hdR
      ∀ g : TwoStageEncoding B r.encodingShape,
      ∃ s, ∃ c : BalancedMeasurement g s, r.Feasible (r.measurements s L c.toMeasuredPair.profile)

end OAI.NumberTheory.Transcendence.PadicSchanuel
