module
public import OAI.Yamabe.TorusCap.Boundary.CuttingWindow
public import OAI.Yamabe.TorusCap.Boundary.CollarGaugeTraceData
public import OAI.Yamabe.TorusCap.BoundaryGaugeProblem
public import OAI.Yamabe.TorusCap.Boundary.CompactnessFormulaData
public import OAI.Yamabe.Manifolds.MeasuredManifold
public import OAI.Yamabe.Manifolds.Boundary
import OAI.Yamabe.Manifolds.Tube.Differential
import OAI.Yamabe.Manifolds.FiniteProducts
import OAI.Yamabe.TorusCap.Boundary.CollarCut
import OAI.Yamabe.TorusCap.Boundary.CollarTrace
import OAI.Yamabe.TorusCap.Boundary.CollarGaugeTrace
import OAI.Yamabe.TorusCap.Boundary.GaugeNormal
import OAI.Yamabe.Manifolds.Bundle.SobolevConfigs
import OAI.Yamabe.Gauge.SobolevEquation
public import OAI.Yamabe.TorusCap.Boundary.CuttingSeam
public import OAI.Yamabe.TorusCap.Boundary.CollarRestrictionDefinitions
import OAI.Yamabe.TorusCap.Boundary.CollarRestriction
import OAI.Yamabe.Gauge.Restriction
import OAI.Yamabe.Gauge.ConfigurationAction
import OAI.Yamabe.Gauge.EquationRestriction

namespace OAI

/-!
# Installing the window on a manifold

Here all the hypotheses on one side of the seam are discharged by the
collar bundle trivialization, ordinary cylinder equation, and Sobolev theory.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace Yamabe.TorusCap.Boundary.Cutting

open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8
open Yamabe.Manifolds Yamabe.Monopole Yamabe.Sobolev Yamabe.Boundary Jet Yamabe.Gauge Filter

open Collar

abbrev Bil := BoundaryFiber →L[ℝ] BoundaryFiber →L[ℝ] TangentialFiber

def frame (R : Bil) : Frame traceAction where
  J i := BoundaryFiber.tanL.comp (BoundaryFiber.sym i)
  e := Hexagonal.e
  B := R
  σ := Spinor.gauge.dLie
  injective := Spinor.gauge.injective_dLie Spinor.gauge_injective
  br := Lie.ad GaugeGroup
  tr := TangentialTrace.coeTrace
  gauge := GaugeTrace.matrix
  infinitesimal := ContinuousLinearEquiv.refl ℝ _

venues X E
include E
variable [CompactSpace X] [DimensionLEFour E] [HasBoundaryCharts X ⊤]
variable (t : Tube X Tor3) (B : FramedBundle X Tor3 SpinGaugeGroup) [Fact (B.bundle.Regular ⊤)] (q : Equation X)

def collarJetTraces : JetTraces (collarProblem t B q) where
  side := t.side
  fieldsOnCollar x := configurationLocal t B (configuration x)
  outputsOnCollar y := outputLocal t B (y : OutputSpace B.bundle M).val
  gaugesOnCollar g := cutMatrix t B (g : SobolevGaugeGroup B.bundle (M+2))
  lieFieldsOnCollar ξ := lieLocal t B (ξ : B.bundle.gaugeAlgebraBundle.SobolevSections (M+2))
  configurationJets := configurationJets t B (M+1)
  outputJets := outputJets t B M
  gaugeJets := gaugeJets t B (M+2)
  lieJets := lieJets t B (M+2)

structure CompatibleTraces : Prop where
  gauge (g : SobolevGaugeGroup B.bundle (M+2)) :
    (gaugeTrace t B _ g).matrix = gaugeJets t B (M+2) 0 g
  infinitesimal : (gaugeTrace t B (M+2)).dLie = lieTrace t B (M+2)

omit E [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace X]
    [Space X] [Model X E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] [CompactSpace X] [DimensionLEFour E] [HasBoundaryCharts X
    ⊤] in
private theorem first_sym (R : Bil) {z : Cyl} (hz : z ∈ t.domain) (u : Cyl → BoundaryFiber) :
    Compactness.firstW u t.domain z =
      BoundaryFiber.tanL (dn t.side u z) +
      ∑ i, (frame R).J i (dt t.side u ((frame R).e i) z) := by
  simp only [Compactness.firstW, dn, dt, diffWithin_slab_eq u hz, frame,
    ContinuousLinearMap.comp_apply, BoundaryFiber.tanL_apply]

variable {t B q}

omit [MeasurableSpace X] [BorelSpace X] [HasBoundaryCharts X ⊤] in
private theorem evolution (h : CollarCompatible t B q) {R : Bil} (hR : Compactness.Formula R)
    (x : ConfigurationSpace B.bundle (M+1)) :
    Evolution BoundaryFiber.tanL (frame R).J (frame R).e R t.side
      (configurationLocal t B (configuration x)) (outputLocal t B (monopoleMap B.bundle q M x)) := by
  have reg : B.bundle.SmoothConfig 1 (configuration x) :=
    (sobolevConfig_config x).xSm_of_le 1 (by have := high_order M; omega)
  have reg' : SmoothOn 1 (cutConfig t B (configuration x)) t.domain := by
    have s := (smoothOn_configurationLocal h.tube h.bundle reg).clm pack.symm.toContinuousLinearMap
    simpa only [configurationLocal, Function.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply] using s
  filter_upwards [dom_mem_nb t] with z hz
  rw [Q_val _ _ h.validEquation, ← h.operatorWithin_cutConfig reg hz,
    hR.packOut_opW t.uniqueDiffOnLeaves_domain reg' hz, first_sym t R hz]
  rfl

omit [MeasurableSpace X] [BorelSpace X] [HasBoundaryCharts X ⊤] in
private theorem normal (x : ConfigurationSpace B.bundle (M+1)) (z : Cyl) :
    (collarJetTraces t B q).normalField x z = (configurationLocal t B (configuration x) z).normal :=
  BoundaryFiber.normalL_apply _

omit [MeasurableSpace X] [BorelSpace X] [HasBoundaryCharts X ⊤] in
private theorem velocity (x : ConfigurationSpace B.bundle (M+1)) (z : Cyl) :
    (collarJetTraces t B q).normalField x z - (collarJetTraces t B q).normalField 0 z = (variationLocal t B x z).normal := by
  rw [normal, normal]
  have e := config_add 0 x
  rw [zero_add] at e
  rw [e, configurationLocal_add, Pi.add_apply, BoundaryFiber.normal_add, add_sub_cancel_left]

omit [MeasurableSpace X] [BorelSpace X] [HasBoundaryCharts X ⊤] in
private theorem inverse (g : SobolevGaugeGroup B.bundle (M+2)) (z : Cyl) :
    cutMatrix t B g z * cutMatrix t B (g⁻¹ : SobolevGaugeGroup B.bundle (M+2)) z = 1 := by
  have e : gaugeLocal t B g z * gaugeLocal t B (g⁻¹ : SobolevGaugeGroup _ _) z = 1 := by
    simp [gaugeLocal, mul_assoc]
  exact congrArg (fun u : Spinor ≃L[ℝ] Spinor => u.toContinuousLinearMap)
    (show SpinGaugeGroup.pos (gaugeLocal t B g z) * SpinGaugeGroup.pos (gaugeLocal t B (g⁻¹ : SobolevGaugeGroup _ _) z) = 1 by
      rw [← map_mul, e, map_one])

omit [HasBoundaryCharts X ⊤] [MeasurableSpace X] [BorelSpace X] in
theorem sound (h : CollarCompatible t B q) (tr : CompatibleTraces t B) {R : Bil}
    (hR : Compactness.Formula R) :
    (collarJetTraces t B q).TraceConditions (frame R) where
  field_regular := h.regGerm_configurationLocal
  gauge_regular := regGerm_cutMatrix h.tube h.bundle
  lie_regular := regGerm_lieLocal h.tube h.bundle
  field_jet_coeff x _ hk := h.configurationJets_coef hk x
  output_jet_coeff y _ hk := outputJets_coef h.tube h.bundle hk y
  gauge_jet_coeff g _ hk := gaugeJets_coef h.tube h.bundle hk g
  lie_jet_coeff ξ _ hk := lieJets_coef h.tube h.bundle hk ξ
  field_jet_surjective := h.configurationJets_surjective
  lie_jet_surjective := lieJets_surjective h.tube h.bundle
  field_trace x := (TangentialTrace.coeTrace.apply_symm_apply (configurationTrace t B _ x)).symm
  gauge_trace g := (tr.gauge g).symm
  lie_trace ξ := (DFunLike.congr_fun tr.infinitesimal ξ).symm
  inv g := Eventually.of_forall (inverse g)
  evolution := evolution h hR
  gauge x g := by
    filter_upwards [dom_mem_nb t] with z hz
    rw [normal, normal]
    exact dn_gaugeLocal h g x hz
  velocity x ξ := by
    filter_upwards [dom_mem_nb t] with z hz
    rw [normal]
    exact (velocity _ z).trans (n_variationLocal_velocity h ξ x hz)

end Yamabe.TorusCap.Boundary.Cutting

end
end
end OAI

namespace OAI

set_option autoImplicit false

public section
noncomputable section
namespace Yamabe.TorusCap.Boundary.Cutting

open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8
open Yamabe.Manifolds Yamabe.Monopole Yamabe.Gauge Yamabe.Sobolev Analysis.Hilbert Collar

venues X EX
include EX
variable [CompactSpace X] [HasBoundaryCharts X ⊤] [DimensionLEFour EX]
venues L EL
include EL
variable [CompactSpace L] [HasBoundaryCharts L ⊤] [DimensionLEFour EL]
venues R ER
include ER
variable [CompactSpace R] [HasBoundaryCharts R ⊤] [DimensionLEFour ER]

variable {g : Glue L R X Tor3} {b : BundleGluing L R X Tor3 SpinGaugeGroup} {q : Equation X}
  [Fact (b.left.bundle.Regular ⊤)] [Fact (b.right.bundle.Regular ⊤)] [Fact (b.whole.bundle.Regular ⊤)]

omit [HasBoundaryCharts X ⊤] [HasBoundaryCharts L ⊤] [HasBoundaryCharts R ⊤] [MeasurableSpace X] [BorelSpace X] [MeasurableSpace L]
    [BorelSpace L] [MeasurableSpace R] [BorelSpace R] in
theorem splice (h : GluingCompatible g b q)
    (left : ∀ u : SobolevGaugeGroup b.whole.bundle (M+2),
      gaugeTrace g.leftTube b.left _ ((leftRestriction g b).pullbackGauge _ u) = gaugeTrace g.tube b.whole _ u)
    (right : ∀ u : SobolevGaugeGroup b.whole.bundle (M+2),
      gaugeTrace g.rightTube b.right _ ((rightRestriction g b).pullbackGauge _ u) = gaugeTrace g.tube b.whole _ u) :
    JetTraces.Splice
      (collarJetTraces g.leftTube b.left (leftEq g b.rotationBundle q))
      (collarJetTraces g.rightTube b.right (rightEq g b.rotationBundle q))
      (collarProblem g.tube b.whole q)
      (configurationSplitting g b (M+1)) (outputSplitting g b M) (gaugeSplitting g b (M+2)) where
  injective_configuration := h.configurationSplitting_injective
  injective_target := outputSplitting_injective h.glue h.bundle
  injective_gauge := gaugeSplitting_injective h.glue h.bundle
  tr_configuration x := Prod.ext
    (congrArg TangentialTrace.coeTrace.symm (h.configurationTrace_pullXC_left x))
    (congrArg TangentialTrace.coeTrace.symm (h.configurationTrace_pullXC_right x))
  tr_gauge u := Prod.ext (left u) (right u)
  configuration_act u x := Prod.ext
    ((ok_leftRestriction h.glue h.bundle).pullbackConfig_act (M+1) u x)
    ((ok_rightRestriction h.glue h.bundle).pullbackConfig_act (M+1) u x)
  target_act u y := Prod.ext
    ((ok_leftRestriction h.glue h.bundle).pullbackOutput_lin M u y)
    ((ok_rightRestriction h.glue h.bundle).pullbackOutput_lin M u y)
  chain x := Prod.ext
    ((ok_leftRestriction h.glue h.bundle).Q_pullbackConfig (fits_leftRestriction g b q) h.validEquation M x)
    ((ok_rightRestriction h.glue h.bundle).Q_pullbackConfig (fits_rightRestriction g b q) h.validEquation M x)
  rangeX := h.mem_range_configurationSplitting_iff
  rangeY := mem_range_outputSplitting_iff h.glue h.bundle
  rangeG := mem_range_gaugeSplitting_iff h.glue h.bundle
  rangeL := mem_range_lieSplitting_iff h.glue h.bundle

end Yamabe.TorusCap.Boundary.Cutting

end

end

end OAI
