module
public import OAI.Yamabe.CountTransfer.Hypotheses
public import OAI.Yamabe.CountTransfer.SectorLaw
public import OAI.Yamabe.TorusCap.DegreeGluing.Definitions
import OAI.Yamabe.CountTransfer.Isolation
import OAI.Yamabe.TorusCap.Marking.LabelBasic
import OAI.Yamabe.TorusCap.Marking.LabelCapture
import OAI.Yamabe.TorusCap.Marking.LocalDegree
import OAI.Yamabe.TorusCap.Marking.ReferenceDiskBundle
import OAI.Yamabe.Gauge.TraceComponent
import OAI.Yamabe.TorusCap.Boundary.DegreeComparison
import OAI.Yamabe.TorusCap.Boundary.CuttingBridge
import OAI.Yamabe.TorusCap.CollarGauge.GaugeProblemValidity
import OAI.Yamabe.TorusCap.Boundary.CollarRestriction
import OAI.Yamabe.TorusCap.DegreeGluing.Transmission
import OAI.Yamabe.CountTransfer.GluedEquations
import OAI.Yamabe.TorusCap.Cigar.TransmissionIdentities
import OAI.Yamabe.TorusCap.Cigar.TransmissionField
import OAI.Yamabe.Fredholm.MonopoleCount
import OAI.Yamabe.Fredholm.RestrictedGaugeGroup
import OAI.Yamabe.Gauge.MonopoleMap
import OAI.Yamabe.Monopole.FamilyDef
import OAI.Yamabe.Degree.GaugeDegree
import OAI.Yamabe.Fredholm.SobolevIsolation
import OAI.Yamabe.Gauge.SmoothGauges
import OAI.Yamabe.Gauge.FramedTrace
import OAI.Yamabe.Manifolds.SmoothGroupHom.BoundarySurjectivity
import OAI.Yamabe.Gauge.ConfigurationAction
import OAI.Yamabe.Manifolds.Bundle.SobolevConfigs
import OAI.Yamabe.Gauge.Restriction

import OAI.Yamabe.Gauge.EquationRestriction
import OAI.Yamabe.TorusCap.Slope.SlopeFacts
import OAI.Yamabe.Gauge.RegularAction
import OAI.Yamabe.Manifolds.FramedBundle.Basic
import OAI.Yamabe.Manifolds.ParameterDomains
import OAI.Yamabe.Manifolds.HalfSpace
import OAI.Yamabe.TorusCap.Marking.ReferenceSmooth

namespace OAI

/-!
Proof of the closed-cut count comparison.
The main argument is in namespace `MarkedSolution` (the data at one sector fit).
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 8

noncomputable section

namespace Yamabe.TorusCap.Marking.ReferenceSolution

open Manifolds Monopole Cigar DegreeGluing Filter
open scoped Topology

section
open Gauge Fredholm _root_.OAI.Yamabe.TorusCap.Boundary
open scoped Yamabe.NormedInstances

-- Shortcut to keep instance search small.
local instance : Sobolev.Domain DiskBundle := .intro (ℂ × ℝ × ℝ)

abbrev dX := ConfigurationSpace (1 : Bundle DiskBundle SpinGaugeGroup) (gaugeOrder+1)
abbrev dG := SobolevGaugeGroup (1 : Bundle DiskBundle SpinGaugeGroup) (gaugeOrder+2)
abbrev dAct := configurationAction (1 : Bundle DiskBundle SpinGaugeGroup) (gaugeOrder+1)

/-! ## Radius choice

On the fixed cap, choose the tolerances so the near-reference condition
ensures the marking and (for sliced points) slice smallness.
-/

structure HolonomyBounds (p : Slope) (t : TorusAngles) (ε : ℝ) : Prop where
  mark {y : dX} : dist y (capField t) < ε → Label.MarkedConfiguration p t (configuration y)
  small {u : TangentialTrace} : dist u (referenceTrace t) < ε → TangentialTrace.longitudinalProjection t (u - referenceTrace t) = 0 → smallTrace t u

theorem eventually_holonomyBounds :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (p : Slope), ∀ t ∈ p.labels, HolonomyBounds p t ε := by
  apply eventually_nhdsWithin_of_eventually_nhds
  refine eventually_all.mpr fun p => (eventually_all_finite p.finite_labels).mpr fun t _ => ?_
  have hm : {y : dX | Label.MarkedConfiguration p t (configuration y)} ∈ 𝓝 (capField t) := by
    let i := Param.mk (capField t)
    have sm : SmoothAt ⊤ (Param.val : Param dX → dX) i := smooth_param_val _
    refine Label.mark_open (p := p) (t := t) (i := i) (n := 0) (c := fun j => configuration j.val) ?_ ?_
    · intro x
      exact (sa_iff_xMix.mp sm x).configFamilyAt 0 le_top (by unfold gaugeOrder; omega)
    · change Label.MarkedConfiguration p t (configuration (capField t))
      rw [cfg_capField]
      exact Label.mark_reference p t
  have hu : {u | TangentialTrace.longitudinalProjection t (u - referenceTrace t) = 0 → smallTrace t u} ∈ 𝓝 (referenceTrace t) :=
    (smallTrace_referenceTrace t).eventually
  filter_upwards [eventually_ball_subset hm, eventually_ball_subset hu]
    with ε hm' hu'
  exact ⟨fun h => hm' h, fun h => hu' h⟩

/-! ## Disk bundle gauges -/

theorem continuous_dG (g : dG) : Continuous g.val :=
  (SobolevGaugeGroup.continuous_eval_one _).comp (continuous_const.prodMk continuous_id)

open scoped LieCharts in
/-- Nullity criterion for the disk bundle gauge component. -/
theorem component_dG (g : dG) :
    g ∈ connectedComponent 1 ↔ HomotopicToOne g.val := by
  refine comb_component_iff SobolevGaugeGroup.val SobolevGaugeGroup.val_injective (SobolevGaugeGroup.continuous_eval_one _)
    (fun _ => rfl) (fun u => u.rot) ?_ ?_ g
  · simpa only [Bundle.smoothBundleMap_one_left, Bundle.smoothFrame_one] using
      SobolevGaugeGroup.dense_smooth (1 : Bundle DiskBundle SpinGaugeGroup) (gaugeOrder+2)
  · intro F hF hrot
    obtain ⟨w, hw, sm⟩ := SobolevGaugeGroup.exists_smooth_family (1 : Bundle DiskBundle SpinGaugeGroup) (gaugeOrder+2)
      (u := fun t x => F (t,x)) (fun t x => hrot (t,x))
      (Bundle.smoothBundleMap_one_left.mpr (Bundle.smoothFrame_one.mpr hF))
    exact ⟨w, sm.continuous, hw⟩

/-- Trace component criterion. -/
theorem trace_dG {p : Slope} {t : TorusAngles}
    (ht : (DiskBundle.tube p).Regular) (hb : (DiskBundle.framedSpinBundle p t).Compatible (DiskBundle.tube p))
    (g : dG) :
    gaugeTrace (DiskBundle.tube p) (DiskBundle.framedSpinBundle p t) (gaugeOrder+2) g ∈ connectedComponent 1 ↔
      HomotopicToOne g.val := by
  rw [GaugeTrace.mem_component_iff, ← cNull_mid_iff p g.val (continuous_dG g)]
  simp only [comb_gaugeTrace ht hb g]
  have hc : Continuous (fun y => (DiskBundle.framedSpinBundle p t).frame (0,y)) :=
    (Bundle.smoothFrame_one.mp hb.frame_mid).continuous
  exact HomotopicToOne.conj_iff (f := g.val ∘ (DiskBundle.tube p).centralSlice) hc

/-- Invariance under null gauges (in particular Dirichlet gauges). -/
theorem mark_act (p : Slope) (t : TorusAngles) (g : dG) (hn : HomotopicToOne g.val) (y : dX) :
    Label.MarkedConfiguration p t (configuration (dAct.act g y)) ↔ Label.MarkedConfiguration p t (configuration y) := by
  rw [dAct, config_configurationAction_act]
  refine Label.mark_act_null ?_ ⟨?_, g.rot⟩ hn
  · exact (sobolevConfig_config y).xSm_of_le 0 (by unfold gaugeOrder; omega)
  · exact SobolevGaugeGroup.hSm g (k := 1) (by unfold gaugeOrder; omega)

theorem HolonomyBounds.mark_near {p : Slope} {t : TorusAngles} {ε : ℝ} {u v : TangentialTrace}
    {y : dX}
    (h : HolonomyBounds p t ε) (hy : Localization.Seam.NearCap p t ε u v y) :
    Label.MarkedConfiguration p t (configuration y) := by
  obtain ⟨g, hg, hdist⟩ := hy.cap
  have hn : HomotopicToOne g.val :=
    (cNull_mid_iff p g.val (continuous_dG g)).mp (HomotopicToOne.one.congr (fun x => (hg x).symm))
  exact (mark_act p t g hn y).mp (h.mark hdist)

/-! ## Passing to open subgroups -/

section
variable {G H : Type}
  [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
  [Group H] [TopologicalSpace H] [Space H] [LieGroup H]

theorem incl_bij (U : OpenSubgroup G) : Function.Bijective U.inclG.dLie := by
  rw [OpenSubgroup.dLie_inclG]
  exact Function.bijective_id

theorem surjective_comp_incl (f : G →G H) (hs : Function.Surjective f.dLie)
    (U : OpenSubgroup G) :
    Function.Surjective (f.comp U.inclG).dLie := by
  rw [SmoothGroupHom.dLie_comp]
  exact hs.comp (incl_bij U).surjective

open scoped LieCharts in
theorem lift_component (f : G →G H) (hs : Function.Surjective f.dLie)
    (U : OpenSubgroup G) (g : U) (hg : f g.val ∈ connectedComponent 1) :
    ∃ z ∈ connectedComponent g, f z.val = 1 := by
  rw [← pathComponent_eq_connectedComponent] at hg ⊢
  exact (f.comp U.inclG).lift_joined (surjective_comp_incl f hs U) (Joined.symm hg)
end

theorem good_cut {k : BoundaryAction} {c : InteriorProblem k} (h : c.IsEquivariantProblem)
    (U : OpenSubgroup c.GaugeGroup) :
    (c.cut U.inclG).IsEquivariantProblem where
  action := h.action.pull U.inclG U.isClosed.isClosedEmbedding_subtypeVal
    ⟨ContinuousLinearMap.id ℝ _, by rw [OpenSubgroup.dLie_inclG]; rfl⟩
  representation := h.representation.pull U.inclG
  surjective := surjective_comp_incl _ h.surjective U
  contDiff_tr := h.contDiff_tr
  contDiff_f := h.contDiff_f
  tr_action g x := h.tr_action g.val x
  f_action g x := h.f_action g.val x

/-! ## Specialize at a sector fit -/

/-- Package all data at which the comparison is made.

`e` exterior sector; `p` slope; `t` label; `B`, `v` closed bundle and marking;
`u`, `fr` exterior identification and seam framing, witnessing the fit.
-/
structure MarkedSolution where
  ρ : ℝ
  ε : ℝ
  s : CountTransfer
  see : s.Hypotheses ρ ε
  e : FramedBundle s.exterior Tor3 SpinGaugeGroup
  [efact : Fact (e.bundle.Regular ⊤)]
  sector : s.Sector e
  works : CompatibleProblems s e ρ
  p : Slope
  t : TorusAngles
  label : t ∈ p.labels
  holonomyBounds : HolonomyBounds p t ε
  B : Bundle (s.filling p) SpinGaugeGroup
  v : DiskBundle → SpinGaugeGroup
  mark : s.Mark p B v
  u : s.exterior → SpinGaugeGroup
  fr : ℝ × Tor3 → SpinGaugeGroup
  fit : s.Matching p t e B v u fr

attribute [local instance] MarkedSolution.efact
local instance (d : MarkedSolution) : Fact (d.B.Regular ⊤) := ⟨d.mark.regular_bundle⟩

namespace MarkedSolution
variable (d : MarkedSolution)

abbrev q := d.s.equation d.p
abbrev gl := d.s.glue d.p
abbrev pb : BundleGluing d.s.exterior DiskBundle (d.s.filling d.p) Tor3 SpinGaugeGroup :=
  -- As d.s.bundleGluing, written out for instance inference.
  ⟨d.e, DiskBundle.framedSpinBundle d.p d.t, ⟨d.B, d.fr⟩, d.u, d.v⟩

-- Closed problem, cut by marking
abbrev S := gaugeSubgroup d.gl.right d.v
abbrev W := marked d.p d.t d.gl.right d.B d.v (fun _ => True)
abbrev whole := collarProblem d.gl.tube d.pb.whole d.q
abbrev sub : OpenSubgroup (SobolevGaugeGroup d.B (gaugeOrder+2)) := cutSubgroup d.B d.S

abbrev closed := d.whole.cut d.sub.inclG
abbrev U : Set d.closed.Configurations := sobolevLocus d.q d.B d.S d.W

-- Transmission
abbrev outer := outside d.s d.e
abbrev cap := capAt d.p d.t
abbrev V : Set (d.outer.Configurations × d.cap.Configurations) :=
    transmissionDomain d.s d.e d.ρ d.p d.t

-- Split fields and gauges
abbrev spl (x : d.closed.Configurations) : d.outer.Configurations × d.cap.Configurations :=
  Collar.configurationSplitting d.gl d.pb (gaugeOrder+1) x
abbrev gauge (g : d.closed.GaugeGroup) : d.outer.GaugeGroup × d.cap.GaugeGroup :=
  Collar.gaugeSplitting d.gl d.pb (gaugeOrder+2) g.val

theorem gluing_compatible : Collar.GluingCompatible d.gl d.pb d.q :=
  CountTransfer.Matching.glueReady d.fit d.see.compatible

theorem q_good : d.q.RegularBackground d.B.rotationBundle := d.gluing_compatible.validEquation
theorem cut_good : IsOpenGaugeCondition d.B d.S :=
  isOpenGaugeCondition_gaugeSubgroup d.gluing_compatible.glue.smooth_right d.mark.regular_bundle d.mark.isMark

theorem closed_good : d.closed.IsEquivariantProblem :=
  good_cut (collarProblem_good d.gluing_compatible.whole) d.sub

theorem raw : d.s.markedCount d.p d.t d.B d.v =
    Degree.absDegree? d.closed.action d.closed.representation d.closed.equation d.U :=
  Fredholm.count?_eq_raw (W := d.W) d.q_good d.cut_good

theorem isolatedSolutionLocus : Degree.IsolatedLocus d.closed.action d.closed.equation d.U :=
  Fredholm.IsolatedLocus.sobolev_isolatedLocus d.q_good d.cut_good (d.see.isolated_marked_solutions d.label d.mark)

/-! ### Torus cap restriction and gauges -/

abbrev r : Restriction (1 : Bundle DiskBundle SpinGaugeGroup) d.B := Collar.rightRestriction d.gl d.pb

theorem r_ok : d.r.Regular := Collar.ok_rightRestriction d.gluing_compatible.glue d.gluing_compatible.bundle

abbrev rightGauge : SobolevGaugeGroup d.B (gaugeOrder+2) →G dG := d.r.pullbackGauge (gaugeOrder+2)

theorem mem_sub (g : SobolevGaugeGroup d.B (gaugeOrder+2)) :
    g ∈ d.sub ↔ HomotopicToOne (d.rightGauge g).val := by
  have hev : (d.rightGauge g).val = Clutching.MarkedFillings.capGauge d.gl.right d.v d.v g.val :=
    d.r_ok.pullbackGauge_val _ g
  rw [hev]
  exact mem_cutSubgroup d.cut_good g

/-- Every class of gauges on the closed cut problem contains a representative
trivial on the cap.

Indeed the restriction is null, hence lies in the identity component;
restriction has surjective derivative, hence we can lift the desired component move.
-/
theorem compress (g : d.closed.GaugeGroup) :
    ∃ g' ∈ connectedComponent g, (d.gauge g').2 = 1 := by
  have hc := (d.mem_sub g.val).mp g.property
  -- Keep the derivative statement syntactically aligned with Collar
  -- (expensive defeq otherwise).
  have h := lift_component ((Collar.rightRestriction d.gl d.pb).pullbackGauge (gaugeOrder+2))
    (Collar.dLie_surjective_right (m := gaugeOrder+2) d.gluing_compatible.glue d.gluing_compatible.bundle)
    d.sub g ((component_dG _).mpr hc)
  exact h

/-- Trace on the whole detects the cut (since it detects nullity on the cap). -/
theorem trace_sub (g : SobolevGaugeGroup d.B (gaugeOrder+2)) :
    d.whole.gaugeTrace g ∈ connectedComponent 1 ↔ g ∈ d.sub := by
  rw [d.mem_sub]
  have h := Cutting.gaugeTrace_pullGG_right d.gluing_compatible.glue d.gluing_compatible.bundle g
  have ht := d.gluing_compatible.right.tube
  have hb := d.gluing_compatible.right.bundle
  have hr : d.gl.rightTube = DiskBundle.tube d.p := d.see.right_collar d.p
  rw [hr] at h ht hb
  change gaugeTrace (DiskBundle.tube d.p) (DiskBundle.framedSpinBundle d.p d.t) (gaugeOrder+2) (d.rightGauge g) =
    d.whole.gaugeTrace g at h
  rw [← h]
  exact trace_dG ht hb _

theorem matching : Cutting.Match d.closed (d.outer.prod d.cap) d.spl d.gauge := by
  have h := Cutting.match_of_glue d.gluing_compatible d.sub.inclG Subtype.val_injective
    (incl_bij d.sub) (fun g hg => ⟨⟨g, (d.trace_sub g).mp hg⟩, rfl⟩)

  have hel : Collar.leftEq d.gl d.pb.rotationBundle d.q = d.s.exteriorEquation :=
    CountTransfer.Matching.leftEq d.fit d.see.compatible
  have her : Collar.rightEq d.gl d.pb.rotationBundle d.q = DiskBundle.equation d.p :=
    CountTransfer.Matching.rightEq d.fit d.see.compatible
  have hl : d.gl.leftTube = d.s.exteriorCollar := d.see.left_collar d.p
  have hr : d.gl.rightTube = DiskBundle.tube d.p := d.see.right_collar d.p
  rw [hel, her, hl, hr] at h
  exact h

/-! ### Into the transmission guard

By definition of the Sobolev island we can apply an allowed gauge to reach a
smooth marked solution. Capture then moves it into the trace slice and both
guards by a gauge in the identity component — in particular, also allowed.
-/

theorem into (x : d.closed.Configurations) (hx : x ∈ d.U) :
    ∃ g, TangentialTrace.longitudinalProjection d.t (d.closed.traceMap (d.closed.action.act g x) - referenceTrace d.t) = 0 ∧
      d.spl (d.closed.action.act g x) ∈ d.V := by
  obtain ⟨z, hz, hw, g, hx⟩ := hx
  let y := toConfigurationSpace d.B (gaugeOrder+1) z
  change x = d.closed.action.act g y at hx
  have he : configuration y = z := config_toConfigurationSpace (sobolevConfig_of_xSm hz.1)
  have hsy : SolutionSet d.q d.B (configuration y) := he.symm ▸ hz
  have hwy : d.W (configuration y) := he.symm ▸ hw

  obtain ⟨u, hu, h⟩ := d.see.restriction d.label d.sector d.mark d.fit y hsy.1 hsy.2 hwy.2
  have hus : u ∈ d.sub := d.sub.isClopen.connectedComponent_subset d.sub.one_mem hu
  let u' : d.closed.GaugeGroup := ⟨u, hus⟩

  refine ⟨u' * g⁻¹, ?_⟩
  rw [hx, AffineAction.mul_act, AffineAction.inv_act_act]
  exact h

/-! ### Back into the closed island

For a Sobolev solution it's enough that it directly passes the marking:
this is invariant under allowed gauges, and one can always reach a smooth
representative.

If the solution splits into a guarded transmission solution, ExteriorConditions gives
the near-reference condition. Thus its cap restriction passes the marking
after a Dirichlet gauge, hence actually passes without gauging (HolonomyBounds.mark_near).
We also get slice smallness here.
-/

def pass (x : d.closed.Configurations) : Prop :=
  Label.MarkedConfiguration d.p d.t (configuration (d.spl x).2)

theorem pass_iff (x : d.closed.Configurations) : d.pass x ↔ d.W (configuration x) := by
  have he : configuration (d.spl x).2 = restriction d.gl.right d.B d.v (configuration x) :=
    d.r_ok.config_pullbackConfig _ x
  rw [pass, he]
  exact ⟨fun h => ⟨trivial, h⟩, And.right⟩

theorem pass_act (g : d.closed.GaugeGroup) (x : d.closed.Configurations) :
    d.pass (d.closed.action.act g x) ↔ d.pass x := by
  have he : (d.spl (d.closed.action.act g x)).2 = dAct.act (d.rightGauge g.val) (d.spl x).2 :=
    d.r_ok.pullbackConfig_act (gaugeOrder+1) g.val x
  unfold pass
  rw [he]
  exact mark_act _ _ _ ((d.mem_sub _).mp g.property) _

theorem mem_of_pass (x : d.closed.Configurations) (hx : d.closed.equation x = 0) (hp : d.pass x) :
    x ∈ d.U := by
  have hw : x ∈ sobolevLocus d.q d.B d.S (fun _ => True) := by
    rw [sobolevLocus_true d.q_good]
    exact hx
  obtain ⟨z, hz, -, g, he⟩ := hw
  refine ⟨z, hz, ?_, g, he⟩
  change x = d.closed.action.act g (toConfigurationSpace d.B (gaugeOrder+1) z) at he
  rw [he, d.pass_act, d.pass_iff, config_toConfigurationSpace (sobolevConfig_of_xSm hz.1)] at hp
  exact hp

theorem back (x : d.closed.Configurations) (hx : d.closed.equation x = 0)
    (hl : TangentialTrace.longitudinalProjection d.t (d.closed.traceMap x - referenceTrace d.t) = 0)
    (hm : d.spl x ∈ transmissionSolutions d.t d.outer d.cap 1 d.V) :
    x ∈ d.U ∧ smallTrace d.t (d.closed.traceMap x) := by
  have ht : Localization.Seam.TransmissionSolution d.s d.e d.ρ d.p d.t 1 (d.spl x).1 (d.spl x).2 :=
    (DegreeGluing.transmission_iff (z := d.spl x) ⟨zero_le_one, le_rfl⟩).mp hm
  have hn : Localization.Seam.NearCap d.p d.t d.ε
      (d.outer.traceMap (d.spl x).1) (d.cap.traceMap (d.spl x).2) (d.spl x).2 :=
    (d.see.exterior.transmission _ d.sector _ _ d.label).near ht
  have he : d.cap.traceMap (d.spl x).2 = d.closed.traceMap x :=
    congrArg Prod.snd (d.matching.tr_configuration x)
  rw [he] at hn
  exact ⟨d.mem_of_pass x hx (d.holonomyBounds.mark_near hn), d.holonomyBounds.small hn.capTrace hl⟩

/-! ### Comparison -/

theorem count :
    d.s.markedCount d.p d.t d.B d.v = transmissionDegree? d.t d.outer d.cap 1 d.V ∧
      OrientationReflection d.t d.outer d.cap 1 := by
  rw [d.raw]
  have tx := d.works.transmission d.p d.t d.label
  exact DegreeComparison.joint d.t (Slope.res_labels d.label) d.closed d.outer d.cap d.spl d.gauge d.U d.V
    d.closed_good tx.good tx.regular.good d.matching ⟨_, Fredholm.restricted_monopoleMap_index d.q_good d.S⟩
    (tx.fredholm 1) d.isolatedSolutionLocus (tx.isolatedSolutionLocus ⟨zero_le_one, le_rfl⟩)
    d.compress d.into d.back

end MarkedSolution
end

/-- For sufficiently small radii, the marked closed count equals the transmission
degree and the transmission problem satisfies the orientation reflection test. -/
public theorem markedCount_eq_transmissionDegree :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ),
    ∀ s : CountTransfer, s.Hypotheses ρ ε →
    ∀ (e : FramedBundle s.exterior Tor3 SpinGaugeGroup) [Fact (e.bundle.Regular ⊤)], s.Sector e → CompatibleProblems s e ρ →
    ∀ (p : Slope), ∀ t ∈ p.labels,
    ∀ B v, s.Mark p B v → s.AdmitsMatching p t e B v →
      s.markedCount p t B v =
        transmissionDegree? t (outside s e) (capAt p t) 1 (transmissionDomain s e ρ p t) ∧
      OrientationReflection t (outside s e) (capAt p t) 1 := by
  refine Eventually.of_forall fun ρ => ?_
  filter_upwards [eventually_holonomyBounds] with ε room
  intro s see e efact sector works p t ht B v mark fits
  obtain ⟨u, fr, fit⟩ := fits
  let d : MarkedSolution := {
    ρ, ε, s, see, e, efact, sector, works, p, t, label := ht,
    holonomyBounds := room p t ht, B, v, mark, u, fr, fit }
  exact d.count

end Yamabe.TorusCap.Marking.ReferenceSolution

end
end OAI
