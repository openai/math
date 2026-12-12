module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.SurfaceCosts
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.QuotientMetric
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.DeckGroups
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.DepthBounds
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Area

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric

open Topology Filter Set MeasureTheory
open scoped UpperHalfPlane ENNReal ContDiff Manifold

/-- Polynomial moments and metric properness via the
Fleet results or compactness. -/
theorem Lub.of_prerequisites [Keel] [CompatibleLocalPrices] : Lub where
  sound {S} _ _ _ _ _ {T} _ _ _ {g} {p} hc := by
    have := hc.reg.base_connected
    have M (r : Depth S) : Integrable (fun x => r.bound g x ^ 2) g.area := by
      rcases hc.world with kc | ⟨q,hq,hg⟩
      · exact ((r.continuous_bound g).pow 2).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      · refine ((CompatibleLocalPrices.moment hq hg r.base (r.m + r.m)).const_mul (r.C ^ 2)).congr ?_
        apply Eventually.of_forall
        intro x
        dsimp
        rw [Depth.bound, mul_pow, Real.rpow_add (by have := g.d_nonneg r.base x; positivity),
          ← sq]
    refine ⟨?_, ?_, ?_, M, fun r => isFiniteMeasure_withDensity_ofReal (M r).2⟩
    · rcases hc.world with kc | ⟨q,hq,hg⟩
      · exact ⟨Cap.refl _⟩
      · exact hq.cap
    · intro x R
      rcases hc.world with kc | ⟨q,hq,hg⟩
      · let := g.metricSpace
        exact (isClosed_le (continuous_const.dist continuous_id) continuous_const).isCompact
      · simp_rw [g.d_comm x]
        exact (Keel.mile hq.toModel hg).compact _ _
    · rcases hc.world with kc | ⟨q,hq,hg⟩
      · infer_instance
      · exact CompatibleLocalPrices.finite hq hg

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric
