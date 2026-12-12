module

public import OAI.Yamabe.CountTransfer.Hypotheses
public import OAI.Yamabe.CountTransfer.SectorLaw
public import OAI.Yamabe.TorusCap.DegreeGluing.Definitions
public import OAI.Yamabe.TorusCap.ChamberDegree.SignedExterior
import OAI.Yamabe.TorusCap.Cigar.ReferenceLinearity
import OAI.Yamabe.Gauge.PolarizedRestriction
import OAI.Yamabe.TorusCap.Boundary.OrientedGluing
import OAI.Yamabe.TorusCap.Cigar.OrientedTransmission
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

/-!
A sector identification matches the marked problem on the closed filling to a transmission
problem. Eliminating the cap gives the exterior count, with its sign when polarizations are
compatible.
-/

namespace OAI

set_option maxSynthPendingDepth 8

noncomputable section

namespace Yamabe.TorusCap.Marking.ReferenceSolution

open Manifolds Monopole Polarization Cigar DegreeGluing Filter
open scoped Topology

section
open Gauge Fredholm _root_.OAI.Yamabe.TorusCap.Boundary
open Index.GaugeSign (SymbolAction)
open scoped Yamabe.NormedInstances

-- Shortcut to keep instance search small.
local instance : Sobolev.Domain DiskBundle := .intro (ℂ × ℝ × ℝ)

abbrev dX := ConfigurationSpace (1 : Bundle DiskBundle SpinGaugeGroup) (gaugeOrder + 1)
abbrev dG := SobolevGaugeGroup (1 : Bundle DiskBundle SpinGaugeGroup) (gaugeOrder + 2)
abbrev dAct := configurationAction (1 : Bundle DiskBundle SpinGaugeGroup) (gaugeOrder + 1)

/-! ## Radius choice

On the fixed cap, choose the tolerances so the near-reference condition
ensures the marking and (for sliced points) slice smallness.
-/

structure HolonomyBounds (p : Slope) (t : TorusAngles) (ε : ℝ) : Prop where
  mark {y : dX} : dist y (capField t) < ε → Label.MarkedConfiguration p t (configuration y)
  small {u : TangentialTrace} : dist u (referenceTrace t) < ε → TangentialTrace.longitudinalProjection t (u - referenceTrace t) = 0 → smallTrace t u

theorem eventually_holonomyBounds_slope (p : Slope) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ t ∈ p.labels, HolonomyBounds p t ε := by
  apply eventually_nhdsWithin_of_eventually_nhds
  refine (eventually_all_finite p.finite_labels).mpr fun t _ => ?_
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

theorem eventually_holonomyBounds (k : ℕ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (p : FillingSide), ∀ t ∈ (FillingSide.slope k p).labels,
      HolonomyBounds (FillingSide.slope k p) t ε :=
  eventually_all.mpr (fun _ => eventually_holonomyBounds_slope _)

/-! ## DiskBundle gauges -/

theorem continuous_dG (g : dG) : Continuous g.val :=
  (SobolevGaugeGroup.continuous_eval_one _).comp (continuous_const.prodMk continuous_id)

open scoped LieCharts in
/-- Nullity criterion for the DiskBundle gauge component. -/
theorem component_dG (g : dG) :
    g ∈ connectedComponent 1 ↔ HomotopicToOne g.val := by
  refine comb_component_iff SobolevGaugeGroup.val SobolevGaugeGroup.val_injective (SobolevGaugeGroup.continuous_eval_one _)
    (fun _ => rfl) (fun u => u.rot) ?_ ?_ g
  · simpa only [Bundle.smoothBundleMap_one_left, Bundle.smoothFrame_one] using
      SobolevGaugeGroup.dense_smooth (1 : Bundle DiskBundle SpinGaugeGroup) (gaugeOrder + 2)
  · intro F hF hrot
    obtain ⟨w, hw, sm⟩ := SobolevGaugeGroup.exists_smooth_family (1 : Bundle DiskBundle SpinGaugeGroup) (gaugeOrder + 2)
      (u := fun t x => F (t, x)) (fun t x => hrot (t, x))
      (Bundle.smoothBundleMap_one_left.mpr (Bundle.smoothFrame_one.mpr hF))
    exact ⟨w, sm.continuous, hw⟩

/-- Trace component criterion. -/
theorem trace_dG {p : Slope} {t : TorusAngles}
    (ht : (DiskBundle.tube p).Regular) (hb : (DiskBundle.framedSpinBundle p t).Compatible (DiskBundle.tube p))
    (g : dG) :
    gaugeTrace (DiskBundle.tube p) (DiskBundle.framedSpinBundle p t) (gaugeOrder + 2) g ∈ connectedComponent 1 ↔
      HomotopicToOne g.val := by
  rw [GaugeTrace.mem_component_iff, ← cNull_mid_iff p g.val (continuous_dG g)]
  simp only [comb_gaugeTrace ht hb g]
  have hc : Continuous (fun y => (DiskBundle.framedSpinBundle p t).frame (0, y)) :=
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

/-! ## Intertwining for products

Helpers for specializing splitting (also keep defeq work down).
-/

theorem intertwine_gauge_structure {X L R : Type}
    [Group X] [TopologicalSpace X] [Space X] [LieGroup X]
    [Group L] [TopologicalSpace L] [Space L] [LieGroup L]
    [Group R] [TopologicalSpace R] [Space R] [LieGroup R]
    (l : X →G L) (r : X →G R)
    {j : ComplexStructure (Lie X)} {jl : ComplexStructure (Lie L)} {jr : ComplexStructure (Lie R)}
    (hl : ∀ x, l.dLie (j x) = jl (l.dLie x))
    (hr : ∀ x, r.dLie (j x) = jr (r.dLie x)) (x) :
    (l.prod r).dLie (j x) = jl.prod jr ((l.prod r).dLie x) := by
  rw [SmoothGroupHom.dLie_prod]
  exact Prod.ext (hl x) (hr x)

theorem intertwine_field_structure {X L R : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup R] [NormedSpace ℝ R]
    {l : X →ᴬ[ℝ] L} {r : X →ᴬ[ℝ] R}
    {j : ComplexStructure X} {jl : ComplexStructure L} {jr : ComplexStructure R}
    (hl : ∀ x, l.contLinear (j x) = jl (l.contLinear x))
    (hr : ∀ x, r.contLinear (j x) = jr (r.contLinear x)) (x) :
    (l.prod r).contLinear (j x) = jl.prod jr ((l.prod r).contLinear x) := by
  exact Prod.ext (hl x) (hr x)

theorem intertwine_equation_structure {X L R : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup R] [NormedSpace ℝ R]
    {l : X →L[ℝ] L} {r : X →L[ℝ] R}
    {j : ComplexStructure X} {jl : ComplexStructure L} {jr : ComplexStructure R}
    (hl : ∀ x, l (j x) = jl (l x))
    (hr : ∀ x, r (j x) = jr (r x)) (x) :
    (l.prod r) (j x) = jl.prod jr ((l.prod r) x) := by
  exact Prod.ext (hl x) (hr x)

/-! ## Specialize at a sector fit -/

/-- Package all data at which the comparison is made.

`e` exterior sector; `p` filling choice; `t` label; `B`, `v` closed bundle and marking;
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
  compatibleProblems : CompatibleProblems s e ρ
  p : FillingSide
  t : TorusAngles
  label : t ∈ (s.slope p).labels
  holonomyBounds : HolonomyBounds (s.slope p) t ε
  B : Bundle (s.filling p) SpinGaugeGroup
  v : DiskBundle → SpinGaugeGroup
  mark : s.Mark p B v
  u : s.exterior → SpinGaugeGroup
  fr : ℝ × Tor3 → SpinGaugeGroup
  fit : s.Matching p t e B v u fr

attribute [local instance] MarkedSolution.efact
local instance (d : MarkedSolution) : Fact (d.B.Regular ⊤) := ⟨d.mark.regular_bundle⟩

theorem exterior_compatible {s : CountTransfer} (hs : s.Compatible)
    {e : FramedBundle s.exterior Tor3 SpinGaugeGroup} (he : s.Sector e) :
    Collar.CollarCompatible s.exteriorCollar e s.exteriorEquation := by
  have hrot : e.rotationBundle = s.exteriorBundle := he.rot
  refine ⟨hs.exterior_collar, he.compatible, ?_, ?_⟩
  · rw [← FramedBundle.bundle_rotationBundle, hrot]
    exact hs.exterior_equation
  · rw [hrot]
    exact hs.exterior_product

namespace MarkedSolution
variable (d : MarkedSolution)

abbrev slope := d.s.slope d.p
abbrev q := d.s.equation d.p
abbrev gl := d.s.glue d.p
abbrev pb : BundleGluing d.s.exterior DiskBundle (d.s.filling d.p) Tor3 SpinGaugeGroup :=
  -- As d.s.bundleGluing, written out for instance inference.
  ⟨d.e, DiskBundle.framedSpinBundle d.slope d.t, ⟨d.B, d.fr⟩, d.u, d.v⟩

-- Closed problem, cut by marking
abbrev S := gaugeSubgroup d.gl.right d.v
abbrev W := marked d.slope d.t d.gl.right d.B d.v (fun _ => True)
abbrev whole := collarProblem d.gl.tube d.pb.whole d.q
abbrev sub : OpenSubgroup (SobolevGaugeGroup d.B (gaugeOrder + 2)) := cutSubgroup d.B d.S

abbrev closed := d.whole.cut d.sub.inclG
abbrev U : Set d.closed.Configurations := sobolevLocus d.q d.B d.S d.W

-- Transmission
abbrev outer := outside d.s d.e
abbrev cap := capAt d.slope d.t
abbrev V : Set (d.outer.Configurations × d.cap.Configurations) :=
    transmissionDomain d.s d.e d.ρ d.p d.t

-- Split fields and gauges
abbrev spl (x : d.closed.Configurations) : d.outer.Configurations × d.cap.Configurations :=
  Collar.configurationSplitting d.gl d.pb (gaugeOrder + 1) x
abbrev gauge (g : d.closed.GaugeGroup) : d.outer.GaugeGroup × d.cap.GaugeGroup :=
  Collar.gaugeSplitting d.gl d.pb (gaugeOrder + 2) g.val

theorem gluing_compatible : Collar.GluingCompatible d.gl d.pb d.q :=
  CountTransfer.Matching.glueReady d.fit d.see.compatible

theorem left_equation : Collar.leftEq d.gl d.pb.rotationBundle d.q = d.s.exteriorEquation :=
  CountTransfer.Matching.leftEq d.fit d.see.compatible

theorem right_equation : Collar.rightEq d.gl d.pb.rotationBundle d.q = DiskBundle.equation d.slope :=
  CountTransfer.Matching.rightEq d.fit d.see.compatible

theorem left_tube : d.gl.leftTube = d.s.exteriorCollar := d.see.left_collar d.p
theorem right_tube : d.gl.rightTube = DiskBundle.tube d.slope := d.see.right_collar d.p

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

/-! ### TorusCap restriction and gauges -/

abbrev r : Restriction (1 : Bundle DiskBundle SpinGaugeGroup) d.B := Collar.rightRestriction d.gl d.pb

theorem r_ok : d.r.Regular := Collar.ok_rightRestriction d.gluing_compatible.glue d.gluing_compatible.bundle

abbrev rightGauge : SobolevGaugeGroup d.B (gaugeOrder + 2) →G dG := d.r.pullbackGauge (gaugeOrder + 2)

theorem mem_sub (g : SobolevGaugeGroup d.B (gaugeOrder + 2)) :
    g ∈ d.sub ↔ HomotopicToOne (d.rightGauge g).val := by
  have hev : (d.rightGauge g).val = Clutching.MarkedFillings.capGauge d.gl.right d.v d.v g.val :=
    d.r_ok.pullbackGauge_val _ g
  rw [hev]
  exact mem_cutSubgroup d.cut_good g

/-- Every component of gauges on the closed cut problem contains a representative
trivial on the cap.

Indeed the restriction is null, hence lies in the identity component;
restriction has surjective derivative, hence we can lift the desired component move.
-/
theorem compress (g : d.closed.GaugeGroup) :
    ∃ g' ∈ connectedComponent g, (d.gauge g').2 = 1 := by
  have hc := (d.mem_sub g.val).mp g.property
  -- Keep the derivative statement syntactically aligned with Collar
  -- (expensive defeq otherwise).
  have h := lift_component ((Collar.rightRestriction d.gl d.pb).pullbackGauge (gaugeOrder + 2))
    (Collar.dLie_surjective_right (m := gaugeOrder + 2) d.gluing_compatible.glue d.gluing_compatible.bundle)
    d.sub g ((component_dG _).mpr hc)
  exact h

/-- Trace on the whole detects the cut (since it detects nullity on the cap). -/
theorem trace_sub (g : SobolevGaugeGroup d.B (gaugeOrder + 2)) :
    d.whole.gaugeTrace g ∈ connectedComponent 1 ↔ g ∈ d.sub := by
  rw [d.mem_sub]
  have h := Cutting.gaugeTrace_pullGG_right d.gluing_compatible.glue d.gluing_compatible.bundle g
  have ht := d.gluing_compatible.right.tube
  have hb := d.gluing_compatible.right.bundle
  rw [d.right_tube] at h ht hb
  change gaugeTrace (DiskBundle.tube d.slope) (DiskBundle.framedSpinBundle d.slope d.t) (gaugeOrder + 2) (d.rightGauge g) =
    d.whole.gaugeTrace g at h
  rw [← h]
  exact trace_dG ht hb _

theorem matching : Cutting.Match d.closed (d.outer.prod d.cap) d.spl d.gauge := by
  have h := Cutting.match_of_glue d.gluing_compatible d.sub.inclG Subtype.val_injective
    (incl_bij d.sub) (fun g hg => ⟨⟨g, (d.trace_sub g).mp hg⟩, rfl⟩)
  rw [d.left_equation, d.right_equation, d.left_tube, d.right_tube] at h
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
  let y := toConfigurationSpace d.B (gaugeOrder + 1) z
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
  Label.MarkedConfiguration d.slope d.t (configuration (d.spl x).2)

theorem pass_iff (x : d.closed.Configurations) : d.pass x ↔ d.W (configuration x) := by
  have he : configuration (d.spl x).2 = restriction d.gl.right d.B d.v (configuration x) :=
    d.r_ok.config_pullbackConfig _ x
  rw [pass, he]
  exact ⟨fun h => ⟨trivial, h⟩, And.right⟩

theorem pass_act (g : d.closed.GaugeGroup) (x : d.closed.Configurations) :
    d.pass (d.closed.action.act g x) ↔ d.pass x := by
  have he : (d.spl (d.closed.action.act g x)).2 = dAct.act (d.rightGauge g.val) (d.spl x).2 :=
    d.r_ok.pullbackConfig_act (gaugeOrder + 1) g.val x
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
  change x = d.closed.action.act g (toConfigurationSpace d.B (gaugeOrder + 1) z) at he
  rw [he, d.pass_act, d.pass_iff, config_toConfigurationSpace (sobolevConfig_of_xSm hz.1)] at hp
  exact hp

theorem back (x : d.closed.Configurations) (hx : d.closed.equation x = 0)
    (hl : TangentialTrace.longitudinalProjection d.t (d.closed.traceMap x - referenceTrace d.t) = 0)
    (hm : d.spl x ∈ transmissionSolutions d.t d.outer d.cap 1 d.V) :
    x ∈ d.U ∧ smallTrace d.t (d.closed.traceMap x) := by
  have ht : Localization.Seam.TransmissionSolution d.s d.e d.ρ d.p d.t 1 (d.spl x).1 (d.spl x).2 :=
    (DegreeGluing.transmission_iff (z := d.spl x) ⟨zero_le_one, le_rfl⟩).mp hm
  have hn : Localization.Seam.NearCap d.slope d.t d.ε
      (d.outer.traceMap (d.spl x).1) (d.cap.traceMap (d.spl x).2) (d.spl x).2 :=
    (d.see.exterior.transmission _ d.sector _ _ d.label).near ht
  have he : d.cap.traceMap (d.spl x).2 = d.closed.traceMap x :=
    congrArg Prod.snd (d.matching.tr_configuration x)
  rw [he] at hn
  exact ⟨d.mem_of_pass x hx (d.holonomyBounds.mark_near hn), d.holonomyBounds.small hn.capTrace hl⟩

theorem cap_compatible : Collar.CollarCompatible (DiskBundle.tube d.slope)
    (DiskBundle.framedSpinBundle d.slope d.t) (DiskBundle.equation d.slope) := by
  have h := d.gluing_compatible.right
  rw [d.right_tube, d.right_equation] at h
  exact h

section
variable {exteriorPolarization : d.s.exterior → SymbolAction} {P : d.s.filling d.p → SymbolAction}

abbrev exteriorComplexData (hp : StandardOnSeam d.s.exteriorCollar d.e exteriorPolarization) :
    d.outer.ComplexData gaugeTraceStructure traceStructure :=
  hp.collarComplexData (exterior_compatible d.see.compatible d.sector)

abbrev capComplexData : d.cap.ComplexData gaugeTraceStructure traceStructure :=
  (standardOnSeam_diskBundle d.slope d.t).collarComplexData d.cap_compatible

theorem cap_complexLinearAt : d.capComplexData.ComplexLinearAt (flatAt d.slope d.t) :=
  complexLinearAt_capField d.cap_compatible

abbrev wholeComplexData (h : CompatibleOnGluing d.gl d.pb exteriorPolarization (fun _ => reference) P) :
    d.whole.ComplexData gaugeTraceStructure traceStructure :=
  h.whole.collarComplexData d.gluing_compatible.whole

abbrev closedComplexData (h : CompatibleOnGluing d.gl d.pb exteriorPolarization (fun _ => reference) P) :
    d.closed.ComplexData gaugeTraceStructure traceStructure :=
  (d.wholeComplexData h).cut d.sub

variable (h : CompatibleOnGluing d.gl d.pb exteriorPolarization (fun _ => reference) P)

theorem signedCount_eq_raw :
    d.s.signedMarkedCount d.p d.t d.B d.v P =
      Degree.complexDegree d.closed.action d.closed.representation d.closed.equation d.U
        (d.closedComplexData h).gaugeStructure (d.closedComplexData h).fieldStructure (d.closedComplexData h).equationStructure :=
  Fredholm.signedCount_eq_raw (W := d.W) h.whole.toIsPolarization

-- Allow the tube and equation data to be presented via equalities: this avoids an
-- expensive rewrite of the full signed matching criterion.
theorem orientedMatching_of_compatible
    {l r ql qr}
    (el : d.gl.leftTube = l) (er : d.gl.rightTube = r)
    (eql : Collar.leftEq d.gl d.pb.rotationBundle d.q = ql)
    (eqr : Collar.rightEq d.gl d.pb.rotationBundle d.q = qr)
    (rl : Collar.CollarCompatible l d.pb.left ql) (rr : Collar.CollarCompatible r d.pb.right qr)
    (pl : StandardOnSeam l d.pb.left exteriorPolarization) (pr : StandardOnSeam r d.pb.right (fun _ => reference))
    (right : ∃ z, (collarProblem r d.pb.right qr).equation z = 0 ∧ (pr.collarComplexData rr).ComplexLinearAt z) :
    Cutting.OrientedMatching d.closed ((collarProblem l d.pb.left ql).prod (collarProblem r d.pb.right qr)) d.spl
      (d.closedComplexData h) ((pl.collarComplexData rl).prod (pr.collarComplexData rr)) := by
  subst l r ql qr
  have hl := Collar.ok_leftRestriction d.gluing_compatible.glue d.gluing_compatible.bundle
  have hr := Collar.ok_rightRestriction d.gluing_compatible.glue d.gluing_compatible.bundle
  refine Cutting.orientedMatching_of_glue d.gluing_compatible d.sub (fun g hg => (d.trace_sub g).mp hg)
    (d.wholeComplexData h) (pl.collarComplexData rl) (pr.collarComplexData rr) ?_ ?_ ?_ right
  · have t := intertwine_gauge_structure
      ((Collar.leftRestriction d.gl d.pb).pullbackGauge (gaugeOrder + 2))
      ((Collar.rightRestriction d.gl d.pb).pullbackGauge (gaugeOrder + 2))
      (hl.dLie_pullGG_gaugeStructure h.left.toIsPolarization h.whole.toIsPolarization h.pullback_left (gaugeOrder + 2))
      (hr.dLie_pullGG_gaugeStructure h.right.toIsPolarization h.whole.toIsPolarization h.pullback_right (gaugeOrder + 2))
    exact t
  · have t := intertwine_field_structure
      (hl.contLinear_pullXC_fieldStructure h.left.toIsPolarization h.whole.toIsPolarization h.pullback_left (gaugeOrder + 1))
      (hr.contLinear_pullXC_fieldStructure h.right.toIsPolarization h.whole.toIsPolarization h.pullback_right (gaugeOrder + 1))
    exact t
  · have t := intertwine_equation_structure
      (hl.pullYC_equationStructure h.left.toIsPolarization h.whole.toIsPolarization h.pullback_left gaugeOrder)
      (hr.pullYC_equationStructure h.right.toIsPolarization h.whole.toIsPolarization h.pullback_right gaugeOrder)
    exact t

theorem orientedMatching (hp : StandardOnSeam d.s.exteriorCollar d.e exteriorPolarization) :
    Cutting.OrientedMatching d.closed (d.outer.prod d.cap) d.spl
      (d.closedComplexData h) ((d.exteriorComplexData hp).prod d.capComplexData) := by
  have tx := d.compatibleProblems.transmission d.p d.t d.label
  exact d.orientedMatching_of_compatible h d.left_tube d.right_tube d.left_equation d.right_equation (exterior_compatible d.see.compatible d.sector)
    d.cap_compatible hp (standardOnSeam_diskBundle d.slope d.t)
    ⟨_, congrArg Prod.fst tx.regular.zero, d.cap_complexLinearAt⟩
end

/-! ### Comparison -/

theorem count :
    d.s.markedCount d.p d.t d.B d.v = (outsideData d.s d.e d.ρ).weakDegree d.t ∧
    ∀ {exteriorPolarization} (hp : StandardOnSeam d.s.exteriorCollar d.e exteriorPolarization) {P}, CompatibleOnGluing d.gl d.pb exteriorPolarization (fun _ => reference) P →
      d.s.signedMarkedCount d.p d.t d.B d.v P = (outsideData d.s d.e d.ρ).signedWeakDegree (d.exteriorComplexData hp) d.t := by
  have tx := d.compatibleProblems.transmission d.p d.t d.label
  obtain ⟨ha, ho, hj⟩ := DegreeComparison.joint d.t (Slope.res_labels d.label) d.closed d.outer d.cap
    d.spl d.gauge d.U d.V
    d.closed_good tx.good tx.regular.good d.matching ⟨_, Fredholm.restricted_monopoleMap_index d.q_good d.S⟩
    (tx.fredholm 1) d.isolatedSolutionLocus (tx.isolatedSolutionLocus ⟨zero_le_one, le_rfl⟩)
    d.compress d.into d.back
  constructor
  · exact d.raw.trans (ha.trans (tx.same ho).symm)
  · intro exteriorPolarization hp P h
    have q := hj (d.closedComplexData h) (d.exteriorComplexData hp) d.capComplexData (d.orientedMatching h hp)
    exact (d.signedCount_eq_raw h).trans (q.trans (tx.signedCount_eq_exterior ho (d.exteriorComplexData hp) d.capComplexData d.cap_complexLinearAt).symm)

end MarkedSolution
end

/-- Uniformly in the sector, the marked counts equal the exterior degrees. The signed
identity uses matching polarizations on the closed and cut manifolds. -/
public theorem markedCount_eq_exteriorDegree (k : ℕ) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ),
    ∀ s : CountTransfer, s.index = k → s.Hypotheses ρ ε →
    ∀ (e : FramedBundle s.exterior Tor3 SpinGaugeGroup) [Fact (e.bundle.Regular ⊤)], s.Sector e → CompatibleProblems s e ρ →
    ∃ je : ∀ {exteriorPolarization}, StandardOnSeam s.exteriorCollar e exteriorPolarization → (outside s e).ComplexData gaugeTraceStructure traceStructure,
      ∀ p, ∀ t ∈ (s.slope p).labels, ∀ B v, s.Mark p B v →
        (s.AdmitsMatching p t e B v → s.markedCount p t B v = (outsideData s e ρ).weakDegree t) ∧
        ∀ exteriorPolarization (hp : StandardOnSeam s.exteriorCollar e exteriorPolarization) P, s.PolarizedMatching p t e B v exteriorPolarization P →
          s.signedMarkedCount p t B v P = (outsideData s e ρ).signedWeakDegree (je hp) t := by
  refine Eventually.of_forall fun ρ => ?_
  filter_upwards [eventually_holonomyBounds k] with ε room
  intro s hk see e efact sector compatibleProblems
  subst k
  refine ⟨fun hp => hp.collarComplexData (exterior_compatible see.compatible sector), ?_⟩
  intro p t ht B v mark
  let d {u fr} (fit : s.Matching p t e B v u fr) : MarkedSolution := {
    ρ, ε, s, see, e, efact, sector, compatibleProblems, p, t, label := ht,
    holonomyBounds := room p t ht, B, v, mark, u, fr, fit }
  constructor
  · rintro ⟨u, fr, fit⟩
    exact (d fit).count.1
  · rintro exteriorPolarization hp P ⟨u, fr, fit, h⟩
    exact (d fit).count.2 hp h

end Yamabe.TorusCap.Marking.ReferenceSolution

end

end OAI
