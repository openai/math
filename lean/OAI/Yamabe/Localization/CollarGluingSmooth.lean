module

public import OAI.Yamabe.Localization.CollarGluingDef
public import OAI.Yamabe.Localization.CylinderEdges
public import OAI.Yamabe.TorusCap.Boundary.CollarEquations
public import OAI.Yamabe.Manifolds.Tube.Covers
public import OAI.Yamabe.Gauge.SobolevOrder
public import OAI.Yamabe.Gauge.ConfigurationAction
public import OAI.Yamabe.Gauge.MonopoleMap
public import OAI.Yamabe.Gauge.SmoothingCriterion
import OAI.Yamabe.Localization.CollarGluingStitch
import OAI.Yamabe.Gauge.GaugeEvaluation
import OAI.Yamabe.Manifolds.Bundle.SobolevConfigs
import OAI.Yamabe.Gauge.SobolevEquation
import OAI.Yamabe.Gauge.TransportProperness
import OAI.Yamabe.Manifolds.Tube.Basic
import OAI.Yamabe.TorusCap.Boundary.TemporalGaugeCompact
import OAI.Yamabe.Manifolds.Bundle.SobolevConvergence
import OAI.Yamabe.Manifolds.Bundle.GaugeIsomorphisms

namespace OAI

set_option autoImplicit false
open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

namespace Yamabe.Localization.Seam.Patch.SobolevRegularity
open Manifolds Monopole TorusCap TorusCap.Boundary Gauge Sobolev Set Filter Topology

/-- Choose witnesses for a predicate when possible, with a default elsewhere. -/
private theorem eventually_choose {I A : Type} {l : Filter I}
    {P : I → A → Prop} {Q : A → Prop}
    (h₀ : ∃ a, Q a)
    (h : ∀ᶠ i in l, ∃ a, Q a ∧ P i a) :
    ∃ f : I → A, (∀ i, Q (f i)) ∧ ∀ᶠ i in l, P i (f i) := by
  let G i := ∃ a, Q a ∧ P i a
  have hh : ∀ i, ∃ a, Q a ∧ (G i → P i a) := by
    intro i
    by_cases hi : G i
    · obtain ⟨a, ha, ha'⟩ := hi
      exact ⟨a, ha, fun _ => ha'⟩
    · obtain ⟨a, ha⟩ := h₀
      exact ⟨a, ha, fun e => (hi e).elim⟩
  obtain ⟨f, hf⟩ := Classical.axiomOfChoice hh
  exact ⟨f, fun i => (hf i).1, h.mono fun i hi => (hf i).2 hi⟩

venues X E
variable [DimensionLEFour E] [CompactSpace X] [HasBoundaryCharts X ⊤]

omit [MeasurableSpace X] [BorelSpace X] [HasBoundaryCharts X ⊤] in
public theorem dir_sob {I : Type} {l : Filter I}
    {q : Equation X} {B : Bundle X SpinGaugeGroup} [Fact (B.Regular ⊤)]
    {z : I → ConfigurationSpace B (gaugeOrder + 1)}
    (h : DirichletCompactOn l q B (fun i => configuration (z i))) :
    ∃ g : I → SobolevGaugeGroup B (gaugeOrder + 2), (∀ i x, ¬Inside x → g i x = 1) ∧
      ∃ z₀, Tendsto (fun i => (configurationAction B (gaugeOrder + 1)).act (g i) (z i)) l (𝓝 z₀) := by
  obtain ⟨u, z₀, ha, hu⟩ := h.whole
  -- include smooth gauges in Sobolev gauge group
  obtain ⟨g, hg, hg'⟩ : ∃ g : I → SobolevGaugeGroup B (gaugeOrder + 2),
      (∀ i x, ¬Inside x → g i x = 1) ∧ ∀ᶠ i in l, (g i).val = u i := by
    refine eventually_choose (Q := fun g : SobolevGaugeGroup B (gaugeOrder + 2) => ∀ x, ¬Inside x → g x = 1)
      (P := fun i g => g.val = u i) ⟨1, fun x _ => by simp⟩ ?_
    filter_upwards [ha.gauge, hu] with i hi hi'
    have hgi := Bundle.gaugeOn_univ.mp hi
    exact ⟨SobolevGaugeGroup.ofSmooth B _ _ hgi, fun x hx => hi' x (mem_univ x) hx, rfl⟩
  -- convert convergence to Sobolev topology
  refine ⟨g, hg, toConfigurationSpace B (gaugeOrder + 1) z₀, ?_⟩
  have hc : B.ConfigConverges l ⊤ (fun i => B.act B (u i) (configuration (z i))) z₀ := ha.conv
  apply (hc.tendsto_toXC (gaugeOrder + 1)).congr'
  filter_upwards [hg'] with i hi
  rw [← hi, ← config_configurationAction_act, toConfigurationSpace_cfg]

/-! ## Smoothing -/

omit [MeasurableSpace X] [BorelSpace X] [HasBoundaryCharts X ⊤] in
private theorem six {B : Bundle X SpinGaugeGroup} [Fact (B.Regular ⊤)] {q : Equation X}
    (hq : q.RegularBackground B.rotationBundle)
    {z : ConfigurationSpace B (gaugeOrder + 1)} (hz : monopoleMap B q gaugeOrder z = 0) :
    B.SmoothConfig 6 (configuration z) ∧ q.operator B (configuration z) = 0 := by
  refine ⟨?_, (Q_eq_zero_iff B gaugeOrder hq z).mp hz⟩
  exact (sobolevConfig_config z).xSm_of_le 6
    ((show 6 + 3 ≤ 16 by decide).trans (high_order _))

section Single
variable {t : Tube X Tor3} {B : FramedBundle X Tor3 SpinGaugeGroup} {q : Equation X}

omit [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] [DimensionLEFour E] [CompactSpace X] [HasBoundaryCharts X
    ⊤] in
/-- Smooth collar frame as a function on X. -/
private theorem frame (hR : Collar.CollarCompatible t B q) {x : X} (hx : x ∈ t.range) :
    B.bundle.SmoothFrameAt ⊤ (B.frame ∘ t.inv) x := by
  have hr := hR.tube.mem_nhds hx
  have hf := (hR.bundle.smooth_frame _ (t.mapsTo_inv hx)).pull
    (hR.tube.smoothOn_inv x hx) t.mapsTo_inv
  have hf' : SmoothAt ⊤ (fun y =>
      (B.bundle.frame (t (t.inv x)) (t (t.inv y)))⁻¹ * B.frame (t.inv y)) x := hf.smoothFrameAt hr
  apply hf'.congr_of_eventuallyEq
  filter_upwards [hr] with y hy
  rw [t.embedding_inv hx, t.embedding_inv hy, Function.comp_apply]

variable [Fact (B.bundle.Regular ⊤)]

omit [MeasurableSpace X] [BorelSpace X] in
private theorem smooth_one
    (hR : Collar.CollarCompatible t B q) (hc : t.Covers)
    (hm : Smoothable B.bundle q t.seam gaugeOrder)
    {z : ConfigurationSpace B.bundle (gaugeOrder + 1)}
    (hz : monopoleMap B.bundle q gaugeOrder z = 0)
    (hs : TemporalGauge.SeamConv t B (pure ()) 6 (fun _ => configuration z)) :
    ∃ g : SobolevGaugeGroup B.bundle (gaugeOrder + 2), (∀ y, g (t.centralSlice y) = 1) ∧
      B.bundle.SmoothConfig ⊤ (configuration ((configurationAction B.bundle (gaugeOrder + 1)).act g z)) := by
  -- collar gauge
  obtain ⟨V, u, _, hV, hseam, hrange, hu, _⟩ := hs
  obtain ⟨hu, hu_dir, hu_z⟩ := eventually_pure.mp hu
  have hu_dir' : ∀ x ∈ t.seam, u () x = 1 := by
    rintro _ ⟨y, rfl⟩
    exact hu_dir y
  -- interior gauge
  obtain ⟨v, hv_dir, hv_z⟩ := (hm z hz).exists
  have hk : 1 + 3 ≤ gaugeOrder + 2 :=
    (show 1 + 3 ≤ 16 by decide).trans (high_order _)
  have hv : B.bundle.Gauge B.bundle 1 v.val := ⟨v.hSm hk, v.rot⟩
  simp only [config_configurationAction_act] at hv_z
  -- stitch
  obtain ⟨w, hw, hw_dir, hw_z⟩ := stitch
    hR.tube.compact_seam.isClosed hV hseam
    (fun _ hx => frame hR (hrange hx))
    (hu.of_le (by decide)) hu_dir' hu_z
    hv hv_dir (fun x hx => hv_z x ((hc x).resolve_right hx))
  -- upgrade to Sobolev gauge
  have h20 : 20 ≤ gaugeOrder + 1 := by
    rw [gaugeOrder, baseOrder_eq]
    decide
  obtain ⟨g, hg⟩ := lift_transport h20 (sobolevConfig_config z)
    (sobolevConfig_of_xSm hw_z) hw.smoothBundleMap hw.rotationBundle rfl
  refine ⟨g, fun y => ?_, ?_⟩
  · exact (congrFun hg _).trans (hw_dir _ (t.centralSlice_mem y))
  · rw [config_configurationAction_act, hg]
    exact hw_z

end Single

venues X' E'
variable [DimensionLEFour E'] [CompactSpace X'] [HasBoundaryCharts X' ⊤]

omit [MeasurableSpace X] [BorelSpace X] [MeasurableSpace X'] [BorelSpace X'] in
public theorem smooth_pair
    {t : Tube X Tor3} {t' : Tube X' Tor3}
    {B : FramedBundle X Tor3 SpinGaugeGroup} {B' : FramedBundle X' Tor3 SpinGaugeGroup}
    {q : Equation X} {q' : Equation X'}
    [Fact (B.bundle.Regular ⊤)] [Fact (B'.bundle.Regular ⊤)]
    {z : ConfigurationSpace B.bundle (gaugeOrder + 1)} {z' : ConfigurationSpace B'.bundle (gaugeOrder + 1)}
    {tx : Bool} {φ θ : TorusAngles} {h ρ : ℝ} {u v : TangentialTrace}
    (hR : Collar.CollarCompatible t B q)
    (hs : t.side = .neg) (hw : 1 / 8 < t.width) (hc : t.Covers)
    (hR' : Collar.CollarCompatible t' B' q')
    (hs' : t'.side = .pos) (hw' : 1 / 8 < t'.width) (hc' : t'.Covers)
    (hm : Smoothable B.bundle q t.seam gaugeOrder)
    (hm' : Smoothable B'.bundle q' t'.seam gaugeOrder)
    (hz : monopoleMap B.bundle q gaugeOrder z = 0)
    (hz' : monopoleMap B'.bundle q' gaugeOrder z' = 0)
    (he : BoundaryConditions tx φ θ h u v ρ t B (configuration z) t' B' (configuration z')) :
    (∃ g : SobolevGaugeGroup B.bundle (gaugeOrder + 2), (∀ y, g (t.centralSlice y) = 1) ∧
      B.bundle.SmoothConfig ⊤ (configuration ((configurationAction B.bundle (gaugeOrder + 1)).act g z))) ∧
    (∃ g : SobolevGaugeGroup B'.bundle (gaugeOrder + 2), (∀ y, g (t'.centralSlice y) = 1) ∧
      B'.bundle.SmoothConfig ⊤ (configuration ((configurationAction B'.bundle (gaugeOrder + 1)).act g z'))) := by
  have z6 := six hR.validEquation hz
  have z6' := six hR'.validEquation hz'
  obtain ⟨hc1, hc2⟩ := TemporalGauge.compact_edges le_rfl hR hs hw hR' hs' hw'
    (K := {θ}) isCompact_singleton (l := pure ())
    (z := fun _ => configuration z) (z' := fun _ => configuration z')
    (tx := tx) (φ := φ) (θ := fun _ => θ) (ρ := ρ)
    (Eventually.of_forall fun _ =>
      ⟨z6.1, z6.2, z6'.1, z6'.2, rfl, h, u, v, he⟩)
  exact ⟨smooth_one hR hc hm hz hc1, smooth_one hR' hc' hm' hz' hc2⟩

end Yamabe.Localization.Seam.Patch.SobolevRegularity

end OAI

namespace OAI

/-! # Sobolev interface for patching -/

public section

set_option autoImplicit false

namespace Yamabe.Localization.Seam.Patch

open Manifolds Monopole TorusCap TorusCap.Boundary Gauge Sobolev Set Filter Topology

venues X E
variable [DimensionLEFour E] [CompactSpace X] [HasBoundaryCharts X ⊤]

omit [MeasurableSpace X] [BorelSpace X] [HasBoundaryCharts X ⊤] in
/-- Bridge: smooth convergence up to Dirichlet gauge implies Sobolev
convergence after Dirichlet gauges. -/
theorem DirichletCompactOn.sob {I : Type} {l : Filter I}
    {q : Equation X} {B : Bundle X SpinGaugeGroup} [Fact (B.Regular ⊤)]
    {z : I → ConfigurationSpace B (gaugeOrder + 1)}
    (h : DirichletCompactOn l q B (fun i => configuration (z i))) :
    ∃ g : I → SobolevGaugeGroup B (gaugeOrder + 2), (∀ i x, ¬Inside x → g i x = 1) ∧
      ∃ z₀, Tendsto (fun i => (configurationAction B (gaugeOrder + 1)).act (g i) (z i)) l (𝓝 z₀) :=
  SobolevRegularity.dir_sob (z := z) h

venues X' E'
variable [DimensionLEFour E'] [CompactSpace X'] [HasBoundaryCharts X' ⊤]

omit [MeasurableSpace X] [BorelSpace X] [MeasurableSpace X'] [BorelSpace X'] in
/-- A pair solving the boundary conditions admits smooth representatives
up to Dirichlet gauges, without using energy. -/
theorem smooth_pair
    {t : Tube X Tor3} {t' : Tube X' Tor3}
    {B : FramedBundle X Tor3 SpinGaugeGroup} {B' : FramedBundle X' Tor3 SpinGaugeGroup}
    {q : Equation X} {q' : Equation X'}
    [Fact (B.bundle.Regular ⊤)] [Fact (B'.bundle.Regular ⊤)]
    {z : ConfigurationSpace B.bundle (gaugeOrder + 1)} {z' : ConfigurationSpace B'.bundle (gaugeOrder + 1)}
    {tx : Bool} {φ θ : TorusAngles} {h ρ : ℝ} {u v : TangentialTrace}
    (hR : Collar.CollarCompatible t B q)
    (hs : t.side = .neg) (hw : 1 / 8 < t.width) (hc : t.Covers)
    (hR' : Collar.CollarCompatible t' B' q')
    (hs' : t'.side = .pos) (hw' : 1 / 8 < t'.width) (hc' : t'.Covers)
    (hm : Smoothable B.bundle q t.seam gaugeOrder)
    (hm' : Smoothable B'.bundle q' t'.seam gaugeOrder)
    (hz : monopoleMap B.bundle q gaugeOrder z = 0)
    (hz' : monopoleMap B'.bundle q' gaugeOrder z' = 0)
    (he : BoundaryConditions tx φ θ h u v ρ t B (configuration z) t' B' (configuration z')) :
    (∃ g : SobolevGaugeGroup B.bundle (gaugeOrder + 2), (∀ y, g (t.centralSlice y) = 1) ∧
      B.bundle.SmoothConfig ⊤ (configuration ((configurationAction B.bundle (gaugeOrder + 1)).act g z))) ∧
    (∃ g : SobolevGaugeGroup B'.bundle (gaugeOrder + 2), (∀ y, g (t'.centralSlice y) = 1) ∧
      B'.bundle.SmoothConfig ⊤ (configuration ((configurationAction B'.bundle (gaugeOrder + 1)).act g z'))) :=
  SobolevRegularity.smooth_pair hR hs hw hc hR' hs' hw' hc' hm hm' hz hz' he

end Yamabe.Localization.Seam.Patch

end

end OAI
