module

public import OAI.Yamabe.Localization.CoreAlignment
public import OAI.Yamabe.TorusCap.Boundary.CollarRestriction
public import OAI.Yamabe.Gauge.ConfigurationAction
import OAI.Yamabe.Monopole.ConfigurationPullback
import OAI.Yamabe.Manifolds.Tube.Basic
import OAI.Yamabe.TorusCap.Boundary.TemporalGaugeIdentities
import OAI.Yamabe.Gauge.SmoothGauges
import OAI.Yamabe.Gauge.Restriction
import OAI.Yamabe.Gauge.EquationRestriction
import OAI.Yamabe.Gauge.FramedTrace
import OAI.Yamabe.Manifolds.SmoothGroupHom.BoundarySurjectivity

namespace OAI

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace Yamabe.Localization.Seam.SeamRestriction

open Manifolds Monopole TorusCap TorusCap.Boundary.Collar TorusCap.Boundary.TemporalGauge Gauge
open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

venues X EX
variable [Sobolev.DimensionLEFour EX]
variable [CompactSpace X]
variable {ρ : ℝ} {t : TorusAngles}

section
variable {T : Tube X Tor3} {B : FramedBundle X Tor3 SpinGaugeGroup} [Fact (B.bundle.Regular ⊤)] {q : Equation X}

open scoped Manifolds.LieCharts in
omit [MeasurableSpace X] [BorelSpace X] in
private theorem lift_gauge (ht : T.Regular) (hB : B.Compatible T)
    {k : BoundaryGauges} (hk : k ∈ connectedComponent 1) :
    ∃ g : SobolevGaugeGroup B.bundle (gaugeOrder + 2), g ∈ connectedComponent 1 ∧
      ExtendsBoundaryGauge (gaugeLocal T B g.val) k := by
  rw [← pathComponent_eq_connectedComponent] at hk
  have hs : Function.Surjective (gaugeTrace T B (gaugeOrder+2)).dLie := by
    rw [dLie_gaugeTrace ht hB]
    exact lieTrace_surjective ht hB
  obtain ⟨g,hg,rfl⟩ := SmoothGroupHom.lift_joined_one _ hs hk
  exact ⟨g, pathComponent_subset_component _ hg, fun y =>
    (comb_gaugeTrace ht hB g y).symm⟩

omit [MeasurableSpace X] [BorelSpace X] in
theorem lift_gaugedTrace (ht : T.Regular) (hside : T.side = .both) (hw : T.width = 1/4)
    (hB : B.Compatible T) (x : ConfigurationSpace B.bundle (gaugeOrder + 1))
    (h : HasGaugedTrace cuffCore ρ t (cutConfig T B (configuration x))) :
    ∃ g : SobolevGaugeGroup B.bundle (gaugeOrder + 2), g ∈ connectedComponent 1 ∧
      SmallCoulombTrace ρ t (cutConfig T B (configuration ((configurationAction B.bundle (gaugeOrder+1)).act g x))) := by
  obtain ⟨k,hk,hfine⟩ := h
  obtain ⟨g,hg,he⟩ := lift_gauge ht hB hk
  have hsm : B.bundle.Gauge B.bundle 7 g.val := ⟨g.hSm (k := 7) (by rw [gaugeOrder, baseOrder_eq]; decide), g.rot⟩
  have hdom : cuffCore ⊆ T.domain := by
    rw [Tube.domain, Tube.span, hside, hw]
    exact Set.prod_mono (Side.mono .both (by norm_num : (1:ℝ)/5 ≤ 1/4)) Set.Subset.rfl
  have hf := hfine _ ((sound_cutG ht hB hsm).mono hdom) he
  refine ⟨g,hg,hf.congr zero_collar (slab_collar _) (slab_collar _) ?_⟩
  intro p hp
  rw [config_configurationAction_act, cutConfig_act ht hB hB (hdom hp)
    ((hsm.1 _).of_le (by decide))]
  exact Bundle.actWithin_of_mem ((T.isOpen_domain hside).mem_nhds (hdom hp))

omit [Fact (B.bundle.Regular ⊤)] [MeasurableSpace X] [BorelSpace X] in
theorem coulomb (hr : CollarCompatible T B q) {x : ConfigurationSpace B.bundle (gaugeOrder + 1)}
    (h : SmallCoulombTrace ρ t (cutConfig T B (configuration x))) :
    TangentialTrace.longitudinalProjection t (TangentialTrace.coeTrace.symm (configurationTrace T B (gaugeOrder + 1) x) - referenceTrace t) = 0 := by
  obtain ⟨v,hv,hc⟩ := h.coulomb
  have he : TangentialTrace.coeTrace.symm (configurationTrace T B (gaugeOrder + 1) x) = v := by
    apply TangentialTrace.ext
    intro y
    rw [TangentialTrace.coeTrace_symm_apply, hr.configurationTrace_eval, hv]
    rfl
  rwa [he]
end

venues A EA
venues D ED
variable [Sobolev.DimensionLEFour EA] [Sobolev.DimensionLEFour ED]
variable [CompactSpace A] [CompactSpace D]
variable {m : Glue A D X Tor3} {b : BundleGluing A D X Tor3 SpinGaugeGroup}
variable [Fact (b.left.bundle.Regular ⊤)] [Fact (b.right.bundle.Regular ⊤)] [Fact (b.whole.bundle.Regular ⊤)]

omit [MeasurableSpace X] [BorelSpace X] [MeasurableSpace A] [BorelSpace A] [MeasurableSpace D]
    [BorelSpace D] in
theorem split_size (hm : m.Regular) (hb : b.Compatible m) (hw : 1/8 < m.tube.width)
    {x : ConfigurationSpace b.whole.bundle (gaugeOrder + 1)}
    (h : SmallCoulombTrace ρ t (cutConfig m.tube b.whole (configuration x))) :
    tubeSize m.leftTube b.left t (configuration (configurationSplitting m b (gaugeOrder+1) x).1) < ρ ∧
    tubeSize m.rightTube b.right t (configuration (configurationSplitting m b (gaugeOrder+1) x).2) < ρ := by
  unfold tubeSize
  constructor
  · have hsub : slab m.leftTube.side ⊆ m.leftTube.domain := slab_subset_domain (by rwa [m.leftTube_width])
    have he := configurationLocal_pullXC_left hm hb x
    calc
      _ = size m.leftTube.side t (cutConfig m.tube b.whole (configuration x)) :=
        size_congr (fun _ hp => pack.injective (he (hsub hp)))
      _ < _ := by rw [m.leftTube_side]; exact h.neg
  · have hsub : slab m.rightTube.side ⊆ m.rightTube.domain := slab_subset_domain (by rwa [m.rightTube_width])
    have he := configurationLocal_pullXC_right hm hb x
    calc
      _ = size m.rightTube.side t (cutConfig m.tube b.whole (configuration x)) :=
        size_congr (fun _ hp => pack.injective (he (hsub hp)))
      _ < _ := by rw [m.rightTube_side]; exact h.pos

omit [Fact (b.right.bundle.Regular ⊤)] [MeasurableSpace X] [BorelSpace X] [MeasurableSpace A] [BorelSpace
    A] [FiniteDimensional ℝ ED] [MeasurableSpace D] [T2Space D] [SecondCountableTopology D]
    [LocallyCompactSpace D] [BorelSpace D] [Unparameterized D] [RegularModel D ⊤] [Sobolev.DimensionLEFour ED] [CompactSpace D] in
theorem split_clamp (hm : m.Regular) (hb : b.Compatible m) (c : Configuration A → ℝ)
    (hc : ∀ g x, c (configuration ((configurationAction b.left.bundle (gaugeOrder+1)).act g x)) = c (configuration x))
    (x : ConfigurationSpace b.whole.bundle (gaugeOrder + 1)) (g : SobolevGaugeGroup b.whole.bundle (gaugeOrder + 2)) :
    c (configuration (configurationSplitting m b (gaugeOrder+1) ((configurationAction b.whole.bundle (gaugeOrder+1)).act g x)).1) =
      c ((b.whole.bundle.pull m.left).act b.left.bundle b.identifyLeft (Configuration.pull m.left (configuration x))) := by
  have hr := ok_leftRestriction hm hb
  change c (configuration ((leftRestriction m b).pullbackConfig _ _)) = _
  rw [hr.pullbackConfig_act, hc, hr.config_pullbackConfig]
  rfl

end Yamabe.Localization.Seam.SeamRestriction

end

end

end OAI
