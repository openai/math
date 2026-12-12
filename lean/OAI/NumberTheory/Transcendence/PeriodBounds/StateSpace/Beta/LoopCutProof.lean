module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Beta.LoopCut
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.RadialCutoffProof
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricVelocity.PointwiseEnergy

/-!
# Circle cutoff — proof

Adapts PeriodBounds.SurfaceMetric.MonodromyConvexity (`Roof.loop` there, including copying proof text;
here giving the radial formula and gap to a specified constant).
-/

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric

open SurfaceEnergy OAI.NumberTheory.Transcendence.Schanuel CAT Set Filter Topology
open scoped unitInterval NNReal

universe u

public theorem LoopCut.of_prerequisites [Hull] [Lub] [Hoist] : LoopCut.{u} where
  spray hc r hk f hf d hs a b := by
    have := hc.reg.base_connected
    have hs' : d.Span _ _ f := (Depth.span_continuousMap hc.reg.cover.isLocalHomeomorph).mpr hs
    have fac : Function.FactorsThrough f r.q := fun _ _ e =>
      ContinuousMap.ext (fun z => r.factors hc.reg hk (hf z) e)
    let y := ContinuousMap.const Circle b
    let θ (x : C(Circle, _)) (t : I) : C(Circle, _) :=
      ⟨fun z => chord (x z) (y z) t, continuous_chord x.continuous y.continuous continuous_const⟩
    have gap := r.gap hc.reg hs' fac y
    refine ⟨gap, (r.spray hc f a y θ ?_ ?_
      (fun _ => ContinuousMap.ext (fun _ => chord_zero ..))
      (fun _ => ContinuousMap.ext (fun _ => chord_one ..))
      ⟨_,hs'⟩ gap fac).imp
      (fun _ h => ⟨h.1,fun n x z => DFunLike.congr_fun (h.2.1 n x) z,h.2.2⟩)⟩
    · exact fun x x' t => (ContinuousMap.dist_le dist_nonneg).mpr fun z =>
        (chord_nonexp_left ..).trans (ContinuousMap.dist_apply_le_dist z)
    · refine fun x t u => (ContinuousMap.dist_le (by positivity)).mpr fun z => ?_
      change dist (chord ..) (chord ..) ≤ _
      rw [dist_chord_time, mul_comm]
      exact mul_le_mul_of_nonneg_right (ContinuousMap.dist_apply_le_dist z) dist_nonneg
  operations ha := ⟨fun h => ha.postOn h, fun hb => ha.pair hb⟩
  energy hk hs := dirichlet_mono hk hs

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric
