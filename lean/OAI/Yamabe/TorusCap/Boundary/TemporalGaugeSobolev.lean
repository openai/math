module

public import OAI.Yamabe.TorusCap.Boundary.TemporalGaugeData
public import OAI.Yamabe.Manifolds.Bundle.SmoothConvergence
public import OAI.Yamabe.TorusCap.BoundaryGauge.Action
public import OAI.Yamabe.Gauge.ConfigurationAction
public import OAI.Yamabe.Gauge.TraceHomomorphism
public import OAI.Yamabe.Manifolds.MeasuredManifold
import OAI.Yamabe.TorusCap.Boundary.TemporalGaugeTube
import OAI.Yamabe.TorusCap.Boundary.TemporalGaugeFlat
import OAI.Yamabe.TorusCap.Boundary.TemporalGaugeLimits
import OAI.Yamabe.TorusCap.Boundary.TemporalGaugeIdentities
import OAI.Yamabe.TorusCap.Boundary.GaugeOnAction
import OAI.Yamabe.Manifolds.Bundle.SobolevConfigs
import OAI.Yamabe.Gauge.FramedTrace
import OAI.Yamabe.Gauge.SmoothGauges
import OAI.Yamabe.Manifolds.Bundle.ConfigConvergence
import OAI.Yamabe.Manifolds.Bundle.SobolevConvergence
import OAI.Yamabe.Monopole.ConfigurationPullback
import OAI.Yamabe.Manifolds.Bundle.ConfigRegularity
import OAI.Yamabe.Manifolds.Bundle.Curvature
import OAI.Yamabe.Manifolds.ParameterDomains
import OAI.Yamabe.Manifolds.FiniteProducts

namespace OAI

/-! Temporal gauge bounds for Sobolev data. -/

noncomputable section
set_option autoImplicit false
set_option maxSynthPendingDepth 8
open scoped Yamabe.NormedInstances

namespace Yamabe.TorusCap.Boundary.TemporalGauge
open Construction

open Manifolds Monopole Collar Set Filter Topology Yamabe.Sobolev Yamabe.Gauge Bundle

section Tube

venues X E
variable [DimensionLEFour E] [CompactSpace X]
variable {t : Tube X Tor3} {B : FramedBundle X Tor3 SpinGaugeGroup} [Fact (B.bundle.Regular ⊤)]

private theorem ord_six : 6 + 3 ≤ gaugeOrder + 1 :=
  le_trans (by decide) (high_order _)

private theorem ord_seven : 7 + 3 ≤ gaugeOrder + 2 :=
  le_trans (by decide) (high_order _)

omit [MeasurableSpace X] [BorelSpace X] in
public theorem continuous_tubeSize (ht : t.Regular) (hw : 1/8 < t.width) (hB : B.Compatible t) :
    Continuous (fun z : TorusAngles × ConfigurationSpace B.bundle (gaugeOrder + 1) =>
      tubeSize t B z.1 (configuration z.2)) := by
  refine continuous_iff_continuousAt.mpr fun p => ?_
  exact TemporalGauge.tendsto_tubeSize ht hw hB isOpen_univ (subset_univ _)
    (continuous_fst.tendsto p) (configConverges_of_sobolev (continuous_snd.tendsto p) ord_six)

omit [MeasurableSpace X] [BorelSpace X] in
public theorem tubeSize_act (ht : t.Regular) (hw : 1/8 < t.width) (hB : B.Compatible t)
    {θ : TorusAngles} {g : SobolevGaugeGroup B.bundle (gaugeOrder + 2)}
    (href : traceGaugeAction.act (gaugeTrace t B (gaugeOrder + 2) g) (referenceTrace θ) = referenceTrace θ)
    (x : ConfigurationSpace B.bundle (gaugeOrder + 1)) :
    tubeSize t B θ (configuration ((configurationAction B.bundle (gaugeOrder + 1)).act g x)) =
      tubeSize t B θ (configuration x) := by
  rw [config_configurationAction_act]
  have hx : B.bundle.SmoothConfig 6 (configuration x) := (sobolevConfig_config x).xSm_of_le 6 ord_six
  have hg : B.bundle.GaugeOn B.bundle 7 g.val univ :=
    ⟨fun a _ => g.hSm ord_seven a, fun a _ => g.rot a⟩
  apply (via_cut ht hw hB isOpen_univ (subset_univ _) (fun a _ => hx a) hg).size_eq_of_reference
  have e : seamG (gaugeLocal t B g.val) = ⇑(gaugeTrace t B (gaugeOrder + 2) g) :=
    funext fun y => (gaugeTrace_apply ht hB g y).symm
  have e' : ⇑(referenceTrace θ) = fun _ => flatReference θ := funext (referenceTrace_apply _)
  funext y
  rw [e, ← e', ← traceGaugeAction_act_eq_onGauge, href]
  exact referenceTrace_apply _ _

end Tube

/-! ## Capture: varying seam gauge tending to identity -/

private def extendG (u : BoundaryGauges) (x : Cyl) : SpinGaugeGroup :=
  SpinGaugeGroup.gauge (u x.2)

private theorem smooth_uncurry_extendG : Smooth 7 (Function.uncurry extendG) := by
  have hu : Smooth 7 (fun p : BoundaryGauges × Tor3 => p.1 p.2) :=
    GaugeTrace.smooth_apply (k := 7) ord_seven
  exact (SpinGaugeGroup.gauge.smooth.of_le le_top).comp (hu.comp (smooth_id.fst.prodMk smooth_id.snd.snd))

private theorem gauge_extendG (u : BoundaryGauges) (s : Set Cyl) :
    P0.GaugeOn P0 7 (extendG u) s := by
  have h : SmoothOn 7 (extendG u) s :=
    smooth_uncurry_extendG.comp_smoothOn (smoothOn_const.prodMk smoothOn_id)
  exact ⟨smoothBundleMapOn_one_left.mpr (smoothFrameOn_one.mpr h), fun _ _ => SpinGaugeGroup.rot_gauge _⟩

private theorem hConv_extendG {I : Type} {l : Filter I} {τ : I → BoundaryGauges}
    (hτ : Tendsto τ l (𝓝 1)) (s : Set Cyl) :
    P0.MapConvergesOn P0 l 7 (fun i => extendG (τ i)) 1 s := by
  have h : Smooth 7 (FilterLimit.extend τ 1 : FilterLimit l → BoundaryGauges) :=
    GaugeTrace.smooth_iff.mpr (smooth_from_param
      (GaugeTrace.smooth_mat.continuous.comp (FilterLimit.continuous_extend.mpr hτ)))
  have e : FilterLimit.extend₂ (fun i => extendG (τ i)) 1 =
      (fun p : FilterLimit l × Cyl => extendG (FilterLimit.extend τ 1 p.1) p.2) := by
    funext ⟨p,x⟩
    cases p with
    | limitPoint => exact (map_one SpinGaugeGroup.gauge).symm
    | «at» => rfl
  intro x _
  rw [e]
  exact smoothBundleMapWithin_one_left.mpr (smoothFrameWithin_one.mpr
    (smooth_uncurry_extendG.comp ((h.comp smooth_id.fst).prodMk smooth_id.snd)).smoothWithin)

public theorem tendsto_size_zero {side : Side} {θ : TorusAngles}
    {U : Set Cyl} (hU : IsOpen U) (hslab : slab side ⊆ U)
    {I : Type} {l : Filter I} {z z' : I → Configuration Cyl} {z₀ : Configuration Cyl}
    {τ : I → BoundaryGauges}
    (hz : (1 : Bundle Cyl SpinGaugeGroup).ConfigConvergesOn l 6 z z₀ U)
    (hτ : Tendsto τ l (𝓝 1))
    (hv : ∀ x ∈ U, z₀.v x = 0)
    (hflat : ∀ x ∈ U, (1 : Bundle Cyl SpinGaugeGroup).adjointGaugeBundle.curvature z₀.A x = 0)
    (htrace : ∀ y : Tor3, (pack (z₀ (0, y))).tan = flatReference θ)
    (he : ∀ᶠ i in l, ∃ k : Cyl → SpinGaugeGroup,
      (1 : Bundle Cyl SpinGaugeGroup).GaugeOn 1 7 k U ∧
      (∀ y, k (0, y) = SpinGaugeGroup.gauge (τ i y)) ∧
      EqOn (z' i) ((1 : Bundle Cyl SpinGaugeGroup).act 1 k (z i)) U) :
    Tendsto (fun i => size side θ (z' i)) l (𝓝 0) := by
  have hu := uniqueDiffOnLeaves_of_isOpen hU
  have hs := ud_slab side
  have hc := hz.mono regularOn_one hu hs hslab
  have h0 : size side θ z₀ = 0 := by
    refine size_zero (hc.limit regularOn_one hs) (fun x hx => hv x (hslab hx)) ?_ htrace
    intro x hx
    have hx' := ((hz.limit regularOn_one hu) _ (hslab hx)).of_le
      (by decide : (1 : ℕ∞) ≤ 6)
    rw [curvatureWithin_mono_of_mem_nhdsWithin hx hs hu
      (mem_of_superset self_mem_nhdsWithin hslab)
      (show P0.adjointGaugeBundle.RegularWithin 2 U x from regularWithin_one.push SpinGaugeGroup.adj) hx'.A,
      curvatureWithin_of_mem_nhds (hU.mem_nhds (hslab hx))]
    exact hflat _ (hslab hx)
  have hc' := hc.actWithin regularOn_one regularOn_one hs (hConv_extendG hτ _)
  rw [actWithin_one] at hc'
  rw [← h0]
  refine (tendsto_size tendsto_const_nhds hc').congr' ?_
  filter_upwards [hc.eventually regularOn_one hs (isCompactness_slab _), he]
    with i hi hz'
  obtain ⟨k,hk,he,hz'⟩ := hz'
  have hvi : GaugeEquivalence side k (z i) (z' i) := by
    refine ⟨hi,hk.mono hslab,?_⟩
    intro x hx
    rw [actWithin_mono hx hs hu (mem_of_superset self_mem_nhdsWithin hslab)
      ((hk.smoothBundleMapOn _ (hslab hx)).of_le (by decide)),
      actWithin_of_mem (hU.mem_nhds (hslab hx))]
    exact hz' (hslab hx)
  exact (hvi.same_size ⟨hi, gauge_extendG _ _, fun _ _ => rfl⟩ he θ).symm

end Yamabe.TorusCap.Boundary.TemporalGauge

end
end OAI
