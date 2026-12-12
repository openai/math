module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.SmoothMetric
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.LipschitzDistance
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.SurfaceMetrics

/-!
# Metrics locally bi-Lipschitz in tiles
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric

open Topology Filter Set MeasureTheory
open scoped UpperHalfPlane ENNReal ContDiff Manifold

theorem ConformalMetric.InducesLocalDistance.tame {S : Type} [MetricSpace S] [ChartedSpace ℂ S] [IsSurface S]
    {g : ConformalMetric S} (h : g.InducesLocalDistance) : Tame S := by
  refine fun c => ⟨fun z hz => ?_, fun x hx => ?_⟩
  · obtain ⟨C,s,hs,hf⟩ := (h.pitch c hz).exists_lip
    exact ⟨C,s,mem_nhdsWithin_of_mem_nhds hs,hf⟩
  · obtain ⟨C,s,hs,hf⟩ := (h.pitch_symm c hx).exists_lip
    exact ⟨C,s,mem_nhdsWithin_of_mem_nhds hs,hf⟩

theorem exists_tame (S : Type) [t : TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] :
    ∃ (m : MetricSpace S) (e : t = m.toUniformSpace.toTopologicalSpace),
      @Tame S (m.replaceTopology e) _ := by
  obtain ⟨g⟩ := nonempty_gown S
  let := g.boundedMetricSpace
  exact ⟨this, rfl, g.wears_bounded.tame⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric
