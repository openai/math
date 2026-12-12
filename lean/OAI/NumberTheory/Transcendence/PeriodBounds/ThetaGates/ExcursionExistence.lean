module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.DiskExcursions
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.PuncturedLines
import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.PlaneCharts
import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.DirichletProblem

/-!
# Sail: existence of disk excursions

Assembly connector to `SurfaceMetric.Plank` for uniformization.
-/

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates

open Set Metric Filter MeasureTheory OAI.Analysis.Harmonic

lemma getChart [SurfaceMetric.Plank] {s} (hs : ExteriorBallDomain s) {z} (hz : z ∈ s) :
    ∃ f, ChartDisk s z f := by
  have hn : sᶜ.Nontrivial := by
    by_contra! sm
    have b := hs.bounded.union sm.finite.isBounded
    rw [union_compl_self] at b
    exact NoncompactSpace.noncompact_univ (Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_univ, b⟩)
  obtain ⟨f, c, d, m, cover⟩ := SurfaceMetric.Plank.uniform hs.isOpen hn z hz
  exact ⟨f, c, d, m, cover⟩

public theorem excursionExistence_holds [SurfaceMetric.Plank] : Sail where
  chart hs _ hz := getChart hs hz
  chart_exit hs _ _ h := h.excursion hs
  truncate C B hC := by
    filter_upwards [hole_small C B hC] with k hk L hL
    exact truncate L ((mul_le_mul_of_nonneg_right hL (hole_pos _ _).le).trans_lt hk)
  disk s hs z := by
    by_cases hz : z ∈ s
    · obtain ⟨f, chart⟩ := getChart hs hz
      obtain ⟨b, exc⟩ := chart.excursion hs
      exact ⟨f, b, exc, fun _ => chart.maps, fun hn => (hn hz).elim⟩
    · refine ⟨fun _ => z, fun _ => z, ⟨⟨?_, .of_forall fun _ => tendsto_const_nhds⟩,
        differentiableOn_const _, rfl, aemeasurable_const, fun m => (hz m).elim,
        fun _ => .of_forall fun _ => rfl⟩, fun m => (hz m).elim, fun _ => rfl⟩
      exact (isCompact_singleton (x := z)).isBounded.subset (image_subset_iff.mpr fun _ _ => rfl)

end OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates
