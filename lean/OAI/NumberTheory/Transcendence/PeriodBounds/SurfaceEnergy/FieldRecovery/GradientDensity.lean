module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.PiecewiseMinimality

/-!
# Squared gradient and area

Calibration for (C3) in *Arithmetic estimates*.
-/
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set Metric Filter MeasureTheory
open scoped Topology ENNReal NNReal unitInterval

class Wheel : Prop where
  smooth
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
      [MeasurableSpace S] [BorelSpace S] (g : ConformalMetric S)
      {θ : S → ℝ} (ht : Lip θ) :
    ∃ sqgrad : S → ℝ, Measurable sqgrad ∧
      (∀ c : Tile S, ∀ᵐ z ∂volume.restrict c.source,
        DifferentiableAt ℝ (θ ∘ c) z ∧
        sqgrad (c z) = (‖fderiv ℝ (θ ∘ c) z‖ / g.stretch c z)^2) ∧
      ∀ r : S → ℝ, Lip r →
        Integrable (fun x => r x ^ 2 * sqgrad x) g.area ∧
        smoothSpin r θ = ∫ x, r x ^ 2 * sqgrad x ∂g.area

  coordinates
      {D : Set ℂ} {v : ℂ → ℝ} (hv : IntegrableOn v D)
      {G : ℂ → Op} (h : MeasurableSet D)
      (hg : ContinuousOn G D) (hp : ∀ z ∈ D, 0 < (G z).det) :
    let area := (volume.restrict D).withDensity (fun z => ENNReal.ofReal (G z).det)
    Integrable (fun z => v z / (G z).det) area ∧
      (∫ z in D, v z) = ∫ z, v z / (G z).det ∂area

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery
