module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Surfaces
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Depth and area decay on a cusp

Toward *Arithmetic estimates* L7629–31. Cusp height in any puncture coordinate:
we normalize to -log |z|.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric

open Metric Set Topology Filter MeasureTheory
open scoped UpperHalfPlane

section

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]

structure CuspChartData (a : Cap S) (t : a.X) (c : Tile S) : Prop where
  puncture : t ∉ range a.ι
  source : c.source = ball 0 1 \ {0}
  tail : map c (𝓝[≠] 0) = comap a.ι (𝓝 t)

end

class SurfaceHeight : Prop where
  cusp
    {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
    (a : Cap S) (t : a.X) (ht : t ∉ range a.ι) :
    ∃ c, CuspChartData a t c
  depth
    {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
    {p : ℍ → S} {g : ConformalMetric S}
    (hp : Fleet .hyp p) (hg : Fits .hyp p g)
    {a : Cap S} {t : a.X} {c : Tile S} (hc : CuspChartData a t c) (x : S) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ z in 𝓝[≠] 0,
      1 + g.d x (c z) ≤ C * Real.log (-Real.log ‖z‖) ∧
      Real.log (-Real.log ‖z‖) ≤ C * (1 + g.d x (c z))
  decay
    {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
    [MeasurableSpace S] [BorelSpace S]
    {p : ℍ → S} {g : ConformalMetric S} (hp : Fleet .hyp p) (hg : Fits .hyp p g) (x : S) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ R in atTop, g.area {y | R ≤ g.d x y} ≤ ENNReal.ofReal (Real.exp (-C*R))

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric
