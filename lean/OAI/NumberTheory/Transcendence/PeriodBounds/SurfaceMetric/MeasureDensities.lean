module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Surfaces

/-!
# Dyes

Vocabulary for measures specified in tiles (e.g., energy).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric

open Topology Filter Set MeasureTheory
open scoped UpperHalfPlane ENNReal ContDiff Manifold

abbrev Dye (T : Type) [TopologicalSpace T] [ChartedSpace ℂ T] := Tile T → ℂ → ℝ≥0∞

namespace Dye

variable {T U S : Type} [TopologicalSpace T] [ChartedSpace ℂ T]
  [TopologicalSpace U] [ChartedSpace ℂ U] [MeasurableSpace S]

/-- Transformation rule (for holomorphic maps). -/
def Change (D : Dye T) (f : T → U) (E : Dye U) : Prop :=
  ∀ (c : Tile T) (d : Tile U),
    ∀ᵐ z ∂(volume.restrict (c.source ∩ (f ∘ c) ⁻¹' d.target)),
      D c z = ENNReal.ofReal (‖deriv (d.symm ∘ f ∘ c) z‖ ^ 2) *
        E d (d.symm (f (c z)))

def LocalMeasureDensity (D : Dye T) (p : T → S) (μ : Measure S) : Prop :=
  ∀ (c : Tile T) ⦃s : Set ℂ⦄, MeasurableSet s → s ⊆ c.source →
    InjOn (p ∘ c) s → μ ((p ∘ c) '' s) = ∫⁻ z in s, D c z

def measure (D : Dye T) (p : T → S) : Measure S :=
  Classical.epsilon (D.LocalMeasureDensity p)

end Dye

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric
