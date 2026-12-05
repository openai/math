module

public import OAI.Yamabe.TorusCap.SpectralAnalysis.Normalize
public import OAI.Yamabe.TorusCap.FourierGradient

namespace OAI

/-!
# Compression and center motion
-/

namespace Yamabe.TorusCap.SpectralAnalysis
public noncomputable section

open Monopole Manifolds Sobolev OAI.Yamabe.Boundary Spectrum
open Gauge (gaugeOrder)
open TangentialTrace (SpectralComponent projection grad energyB)
open FullTrace (plus minus lowMode ofTan tan reflect)
open scoped RealInnerProductSpace Topology NormedInstances

set_option maxSynthPendingDepth 8

open Index
open ContinuousLinearMap (compL)

lemma compression (t) : projection t .positive - projection t .negative =
    tan ∘L (plus t - minus t) ∘L ofTan := by
  refine ContinuousLinearMap.ext fun x => ?_
  have e := congrArg tan (plus_reflect_sub t (ofTan x))
  rw [map_sub, FullTrace.tan_reflect, FullTrace.reflect_ofTan, FullTrace.tan_ofTan, FullTrace.tan_ofTan] at e
  rw [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    sub_apply, map_sub, e]

lemma eventually_proj_lowMode (r : TorusAngles) :
    ∀ᶠ t in 𝓝 r, ∀ u, projection t .low (projection r .low u) = projection t .low u := by
  filter_upwards [polar.persistence r] with t ht u
  apply Function.LeftInverse.injective FullTrace.tan_ofTan
  rw [← lowMode_ofTan, ← lowMode_ofTan, ← lowMode_ofTan, ht]

lemma analyticAt_proj (r : TorusAngles) (s : SpectralComponent) :
    AnalyticAt ℝ (fun t => projection t s ∘L (1 - projection r .low)) r := by
  apply slots.analytic r _ (eventually_proj_lowMode r) s
  let f t := (plus t - minus t) * (1 - lowMode r)
  have ha : AnalyticAt ℝ f r := polar.analytic_a r
  let C : (FullTrace →L[ℝ] FullTrace) →L[ℝ] (TangentialTrace →L[ℝ] TangentialTrace) :=
    compL ℝ TangentialTrace FullTrace TangentialTrace tan ∘L (compL ℝ TangentialTrace FullTrace FullTrace).flip ofTan
  apply ((C.analyticAt (f r)).comp ha).congr
  filter_upwards with t
  rw [compression]
  refine ContinuousLinearMap.ext fun x => ?_
  change tan ((plus t - minus t) (ofTan x - lowMode r (ofTan x))) =
    tan ((plus t - minus t) (ofTan (x - projection r .low x)))
  rw [lowMode_ofTan, ← map_sub]

lemma isCompact_proj_sub (t : TorusAngles) (s : SpectralComponent) (r : TorusAngles) :
    IsCompactOperator (projection t s - projection r s : TangentialTrace →L[ℝ] TangentialTrace) := by
  apply slots.mod _ _ s
  · rw [compression, compression]
    exact (((sign_mod t).trans (sign_mod r).symm).pre _).post _
  · rw [proj_lowMode_eq, proj_lowMode_eq]
    exact (((polar.compact_lowMode t).trans (polar.compact_lowMode r).symm).pre _).post _

end
end Yamabe.TorusCap.SpectralAnalysis

end OAI
