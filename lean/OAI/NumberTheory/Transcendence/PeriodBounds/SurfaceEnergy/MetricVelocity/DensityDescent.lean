module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Surfaces
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricVelocity.DirichletDensity

/-!
# Descent of nonnegative densities

*Arithmetic estimates* C8–10. Definition for a nonnegative density on maps
from open sets in the complex plane. Designed also for fields lifted to a cover;
intended application with compatible data (equality in every chart, also every sheet).
-/

@[expose] public section
noncomputable section

open Set MeasureTheory

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy
open SurfaceMetric

variable {X : Type*}
variable {T S : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [MeasurableSpace S]

def HasPaste (ρ : (ℂ → X) → ℂ → ℝ) (p : T → S)
    (f : T → X) (μ : Measure S) : Prop :=
  ∀ (t : Tile T) (s : Set ℂ), s ⊆ t.source → MeasurableSet s →
    InjOn (p ∘ t) s →
    μ ((p ∘ t) '' s) = ∫⁻ z in s, ENNReal.ofReal (ρ (f ∘ t) z)

open scoped Classical in
/-- Paste a density on maps from opens in ℂ across sheets (bad case arbitrary). -/
def paste (ρ : (ℂ → X) → ℂ → ℝ) (p : T → S)
    (f : T → X) : Measure S :=
  if h : ∃ μ, HasPaste ρ p f μ then h.choose else 0

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy
