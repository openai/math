module

public import OAI.Yamabe.Manifolds.Bundle.CollarConvergence
public import OAI.Yamabe.Manifolds.Bundle.ConfigConvergence
public import OAI.Yamabe.Manifolds.Bundle.GaugeIsomorphisms
public import OAI.Yamabe.TorusCap.Boundary.GaugeTube
public import OAI.Yamabe.Manifolds.FiniteProducts
import OAI.Yamabe.Monopole.ConfigurationPullback
import OAI.Yamabe.Manifolds.Tube.Differential

namespace OAI

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace Yamabe.Localization.Seam.SeamRestriction

/-!
# Cylindrical gauge calculus for SeamRestriction

GaugeConvergence: gauge-adjusted convergence on an open cuff.
-/

open Manifolds Monopole TorusCap TorusCap.Boundary.Collar Set Filter Topology
open Manifolds.Bundle

abbrev trivialB : Bundle Cyl SpinGaugeGroup := 1

def shadow (w : Configuration Cyl) (y : Tor3) : TangentialFiber := (pack (w (0,y))).tan

def edge (a : Cyl → SpinGaugeGroup) (y : Tor3) := a (0,y)

abbrev adjust (a : Cyl → SpinGaugeGroup) (w : Configuration Cyl) := trivialB.act trivialB a w

abbrev GaugeOnCollar (s : Set Cyl) (n : ℕ∞) (a : Cyl → SpinGaugeGroup) :=
    trivialB.GaugeOn trivialB n a s

structure GaugeConvergence (s : Set Cyl) (l : Filter ℕ) (w : ℕ → Configuration Cyl)
    (a : ℕ → Cyl → SpinGaugeGroup) (z : Configuration Cyl) : Prop where
  sound : ∀ᶠ i in l, GaugeOnCollar s ⊤ (a i)
  conv : trivialB.ConfigConvergesOn l ⊤ (fun i => adjust (a i) (w i)) z s

variable {s : Set Cyl} {n : ℕ∞}
variable (hs : IsOpen s) (hzero : ∀ y : Tor3, (0,y) ∈ s)

theorem GaugeOnCollar.so {a} (ha : GaugeOnCollar s n a) : SmoothOn n a s :=
  smoothFrameOn_one.mp (smoothBundleMapOn_one_left.mp ha.1)

include hs in
theorem adjust_mul {a b} (ha : GaugeOnCollar s 1 a) (hb : GaugeOnCollar s 1 b) (w) :
    EqOn (adjust (b * a) w) (adjust b (adjust a w)) s :=
  fun _ hx => without_expected_type
    actWithin_mul (mem_univ _) uniqueDiffOnLeaves_univ regularWithin_one regularWithin_one regularWithin_one
      ((ha.1 _ hx).smoothBundleMapAt (hs.mem_nhds hx)) ((hb.1 _ hx).smoothBundleMapAt (hs.mem_nhds hx)) w

include hs hzero in
theorem shadow_adjust {a} (ha : GaugeOnCollar s 1 a) (w) :
    shadow (adjust a w) = onGauge (SpinGaugeGroup.vert ∘ edge a) (shadow w) := by
  funext y
  have h := tan_pack_actW (uniqueDiffOnLeaves_of_isOpen hs) ha.so ha.2 w hzero y
  rw [actWithin_of_mem (hs.mem_nhds (hzero y))] at h
  exact h

venues X E
variable {t : Tube X Tor3} {B : FramedBundle X Tor3 SpinGaugeGroup} (ht : t.Regular) (hB : B.Compatible t)

include hs hzero ht hB in
omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [FiniteDimensional ℝ E] in
theorem shadow_match {a} (ha : GaugeOnCollar s 1 a) {g} (hg : B.bundle.Gauge B.bundle 1 g)
    {w y} (h : EqOn (cutConfig t B y) w t.domain)
    (he : gaugePointwiseTrace t B g = edge a) :
    configurationPointwiseTrace t B (B.bundle.act B.bundle g y) = shadow (adjust a w) := by
  have et : configurationPointwiseTrace t B y = shadow w :=
    funext fun u => congrArg (fun ξ => (pack ξ).tan) (h (t.centralSlice_domain u))
  rw [shadow_adjust hs hzero ha, configurationPointwiseTrace_act ht hB hB rfl hg.1 hg.2, ← he, et]
  rfl

variable {l : Filter ℕ} {w : ℕ → Configuration Cyl} {a : ℕ → Cyl → SpinGaugeGroup} {z : Configuration Cyl}

include hs in
theorem GaugeConvergence.mul (h : GaugeConvergence s l w a z) {g} (hg : GaugeOnCollar s ⊤ g) :
    GaugeConvergence s l w (fun i => g * a i) (adjust g z) := by
  refine ⟨h.sound.mono (fun _ hi => hg.mul hi), ?_⟩
  refine (h.conv.act regularOn_one regularOn_one hs
    (MapConvergesOn.const (hg.1.of_le le_top))).congr ?_ (fun _ _ => rfl)
  filter_upwards [h.sound] with i hi
  exact adjust_mul hs (hi.of_le le_top) (hg.of_le le_top) _

include hs hzero ht hB in
omit [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] in
/-- Carry cylindrical convergence to cap near seam, using actual transports
of cylinder gauges. Thus seeds the cap patch. -/
theorem GaugeConvergence.uncut (h : GaugeConvergence s l w a z)
    {y : ℕ → Configuration X}
    (hy : ∀ᶠ i in l, EqOn (cutConfig t B (y i)) (w i) t.domain) :
    ∃ V, IsOpen V ∧ t.seam ⊆ V ∧
      (∀ᶠ i in l, B.bundle.GaugeOn B.bundle ⊤ (uncutH t B B (a i)) V) ∧
      B.bundle.ConfigConvergesOn l ⊤ (fun i => B.bundle.act B.bundle (uncutH t B B (a i)) (y i)) (uncutConfig t B z) V := by
  have hu := t.uniqueDiffOnLeaves_domain.inter hs
  have hV : IsOpen (t.embedding '' (t.domain ∩ s)) := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨p,⟨hp,hps⟩,rfl⟩
    have hn := ht.mem_nhds (t.mapsTo hp)
    have hcinv := ((ht.smoothOn_inv _ (t.mapsTo hp)).smoothAt hn).continuousAt
    have hpi : t.inv (t p) ∈ s := by rwa [t.left_inv hp]
    filter_upwards [hn, hcinv.tendsto (hs.mem_nhds hpi)] with x hx hi
    exact ⟨_,⟨t.mapsTo_inv hx,hi⟩,t.embedding_inv hx⟩
  have ha : ∀ᶠ i in l, GaugeOnCollar s ⊤ (a i) := h.sound
  refine ⟨_, hV, ?_, ?_, ?_⟩
  · rintro _ ⟨u,rfl⟩
    exact ⟨_,⟨t.centralSlice_domain u,hzero u⟩,rfl⟩
  · filter_upwards [ha] with i hi
    constructor
    · intro x hx
      exact (uncutH_smoothBundleMapAt ht hB inter_subset_left hV (hi.so.mono inter_subset_right) hx).smoothBundleMapWithin
    · rintro _ ⟨p,⟨hp,hps⟩,rfl⟩
      apply uncutH_rot rfl
      rw [t.left_inv hp]
      exact hi.2 _ hps
  · refine ConfigConvergesOn.of_cut_act ht hB hu inter_subset_left hV
      (ha.mono fun _ hi => (hi.so.mono inter_subset_right).of_le le_top) ?_
    refine (h.conv.mono regularOn_one (uniqueDiffOnLeaves_of_isOpen hs) hu inter_subset_right).congr ?_
      (fun _ _ => rfl)
    filter_upwards [ha,hy] with i hi he
    intro p hp
    rw [actWithin_mono hp hu uniqueDiffOnLeaves_univ univ_mem
      (((hi.1 _ hp.2).of_le le_top).smoothBundleMapAt (hs.mem_nhds hp.2)) _]
    exact actWithin_inj.mpr (he hp.1)

include ht hB in
omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] in
theorem sound_cutG {g} (hg : B.bundle.Gauge B.bundle n g) :
    GaugeOnCollar t.domain n (gaugeLocal t B g) :=
  ⟨(smoothFrameOn_one.mpr (smoothOn_gaugeLocal ht hB hg.1)).smoothBundleMapOn,
    fun _ _ => cutH_rot (B := B) rfl (hg.2 _)⟩

include hzero ht hB in
omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] in
/-- Multiplier aligning cuff gauges to cap gauges on seam.
If the cap patch transitions by fixed base adjustment `b`,
and `k` marks its limiting solution, this multiplies by exactly
their composite trace (extended normally constant). -/
theorem exists_shift {k} (hk : B.bundle.Gauge B.bundle ⊤ k)
    {b} (hb : GaugeOnCollar s ⊤ b) :
    ∃ g, GaugeOnCollar s ⊤ g ∧
      ∀ (a : Cyl → SpinGaugeGroup) (u : X → SpinGaugeGroup),
        (∀ x ∈ t.seam, u x = (uncutH t B B b x)⁻¹ * uncutH t B B a x) →
        gaugePointwiseTrace t B (k * u) = edge (g * a) := by
  let r (p : Cyl) : Cyl := (0,p.2)
  refine ⟨(gaugeLocal t B k ∘ r) * (b ∘ r)⁻¹, ?_, ?_⟩
  · have hr : SmoothOn ⊤ r s := smoothOn_const.prodMk smoothOn_snd
    have hc := sound_cutG ht hB hk
    exact without_expected_type (hc.pull hr (fun _ _ => t.centralSlice_domain _)).mul
      (hb.pull hr (fun _ _ => hzero _)).inv
  · intro a u hu
    funext y
    have hm : t (0,y) ∈ t.seam := t.centralSlice_mem y
    simp only [gaugePointwiseTrace, gaugeLocal, edge, Pi.mul_apply, Pi.inv_apply, Function.comp_apply, r]
    rw [hu _ hm]
    simp only [uncutH, t.left_inv (t.centralSlice_domain y)]
    group

private theorem shadow_tendsto (hu : UniqueDiffOnLeaves s) {w : ℕ → Configuration Cyl}
    (hc : trivialB.ConfigConvergesOn l ⊤ w z s)
    {u : Tor3} (hmem : (0,u) ∈ s) :
    Tendsto (fun i => shadow (w i) u) l (𝓝 (shadow z u)) := by
  simp only [shadow, ← BoundaryFiber.tanL_apply]
  exact without_expected_type
    (BoundaryFiber.tanL.continuous.comp pack.continuous).continuousAt.tendsto.comp
      (hc.tendsto regularOn_one hu hmem)

include hs hzero ht hB in
omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [FiniteDimensional ℝ E] in
/-- With gauge sequences aligned on seam, the two limits have same trace. -/
theorem GaugeConvergence.shadow_eq [l.NeBot] (h : GaugeConvergence s l w a z)
    {y : ℕ → Configuration X} {d : Configuration X} {k : X → SpinGaugeGroup} {u : ℕ → X → SpinGaugeGroup}
    (hy : ∀ᶠ i in l, EqOn (cutConfig t B (y i)) (w i) t.domain)
    (hu : ∀ᶠ i in l, B.bundle.Gauge B.bundle ⊤ (u i))
    (hc : B.bundle.ConfigConverges l ⊤ (fun i => B.bundle.act B.bundle (u i) (y i)) d)
    (hk : B.bundle.Gauge B.bundle ⊤ k)
    (he : ∀ᶠ i in l, gaugePointwiseTrace t B (k * u i) = edge (a i)) :
    shadow z = configurationPointwiseTrace t B (B.bundle.act B.bundle k d) := by
  have hc' := hc.act hB.regular_bundle hB.regular_bundle (MapConvergesOn.const (hk.1.smoothBundleMapOn.of_le le_top))
  have hv := hc'.cutConfig ht hB uniqueDiffOnLeaves_univ t.uniqueDiffOnLeaves_domain subset_rfl (mapsTo_univ ..)
  funext p
  refine tendsto_nhds_unique_of_eventuallyEq
    (shadow_tendsto (uniqueDiffOnLeaves_of_isOpen hs) h.conv (hzero p))
    (shadow_tendsto t.uniqueDiffOnLeaves_domain hv (t.centralSlice_domain p)) ?_
  have hbone : B.bundle.Regular 1 := hB.regular_bundle.of_le le_top
  filter_upwards [hy, hu, he, h.sound] with i hyi hui hei hai
  rw [← act_mul hbone hbone hbone (hui.1.of_le le_top) (hk.1.of_le le_top)]
  exact congrFun (shadow_match hs hzero ht hB
    (hai.of_le le_top) ((hk.mul hui).of_le le_top) hyi hei).symm _

end Yamabe.Localization.Seam.SeamRestriction

end

end

end OAI
