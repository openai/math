module

public import OAI.Yamabe.Manifolds.Boundary
public import OAI.Yamabe.NormedInstances.Basic
public import OAI.Yamabe.TorusCap.Boundary.CollarRestrictionDefinitions
public import OAI.Yamabe.TorusCap.Boundary.CollarEquations
public import OAI.Yamabe.TorusCap.BoundaryGaugeProblem
public import OAI.Yamabe.TorusCap.Boundary.CuttingData
public import OAI.Yamabe.TorusCap.Boundary.CuttingSplice
import OAI.Yamabe.TorusCap.Boundary.CuttingCertificate
import OAI.Yamabe.TorusCap.Boundary.CompactnessFormula
import OAI.Yamabe.TorusCap.Boundary.CollarRestriction
import OAI.Yamabe.Gauge.FramedTrace

/-!
A global gauge transformation restricts to gauges with the same seam trace. The splitting
maps match the closed framed problem with the product of the two cut problems.
-/

namespace OAI

public section
noncomputable section
namespace Yamabe.TorusCap.Boundary.Cutting.TransmissionProof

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

omit ER [MeasurableSpace X] [BorelSpace X] [HasBoundaryCharts X ⊤] [MeasurableSpace L] [BorelSpace L] [HasBoundaryCharts L ⊤] [NormedAddCommGroup ER] [NormedSpace ℝ ER] [FiniteDimensional ℝ ER] [Model R ER] [MeasurableSpace R] [T2Space R] [SecondCountableTopology R] [LocallyCompactSpace R] [BorelSpace R] [Unparameterized R] [RegularModel R ⊤] [CompactSpace R] [HasBoundaryCharts R ⊤] [DimensionLEFour ER] [Fact (b.right.bundle.Regular ⊤)] in
theorem _root_.OAI.Yamabe.TorusCap.Boundary.Cutting.gaugeTrace_pullGG_left (hg : g.Regular)
    (hb : b.Compatible g)
    {m : ℕ} [HighOrder m] (u : SobolevGaugeGroup b.whole.bundle m) :
    gaugeTrace g.leftTube b.left m ((leftRestriction g b).pullbackGauge m u) = gaugeTrace g.tube b.whole m u := by
  refine GaugeTrace.ext fun y => ?_
  rw [gaugeTrace_apply hg.regular_leftTube hb.left, gaugeTrace_apply hg.tube hb.whole,
    gaugePointwiseTrace_pullGG_left hg hb]

omit EL [MeasurableSpace X] [BorelSpace X] [HasBoundaryCharts X ⊤] [NormedAddCommGroup EL] [NormedSpace ℝ EL] [FiniteDimensional ℝ EL] [Model L EL] [MeasurableSpace L] [T2Space L] [SecondCountableTopology L] [LocallyCompactSpace L] [BorelSpace L] [Unparameterized L] [RegularModel L ⊤] [CompactSpace L] [HasBoundaryCharts L ⊤] [DimensionLEFour EL] [MeasurableSpace R] [BorelSpace R] [HasBoundaryCharts R ⊤] [Fact (b.left.bundle.Regular ⊤)] in
theorem _root_.OAI.Yamabe.TorusCap.Boundary.Cutting.gaugeTrace_pullGG_right (hg : g.Regular)
    (hb : b.Compatible g)
    {m : ℕ} [HighOrder m] (u : SobolevGaugeGroup b.whole.bundle m) :
    gaugeTrace g.rightTube b.right m ((rightRestriction g b).pullbackGauge m u) = gaugeTrace g.tube b.whole m u := by
  refine GaugeTrace.ext fun y => ?_
  rw [gaugeTrace_apply hg.regular_rightTube hb.right, gaugeTrace_apply hg.tube hb.whole,
    gaugePointwiseTrace_pullGG_right hg hb]

omit [MeasurableSpace X] [BorelSpace X] [HasBoundaryCharts X ⊤] [MeasurableSpace L] [BorelSpace L] [HasBoundaryCharts L ⊤] [MeasurableSpace R] [BorelSpace R] [HasBoundaryCharts R ⊤] in
/-- The concrete windows have all the hypotheses used in
the cut certificate on the abstract collar data. -/
theorem windows (h : GluingCompatible g b q) :
    let l := collarJetTraces g.leftTube b.left (leftEq g b.rotationBundle q)
    let r := collarJetTraces g.rightTube b.right (rightEq g b.rotationBundle q)
    JetTraces.Splice l r (collarProblem g.tube b.whole q)
      (configurationSplitting g b (M+1)) (outputSplitting g b M) (gaugeSplitting g b (M+2)) ∧
    ∃ f, l.TraceConditions f ∧ r.TraceConditions f := by
  obtain ⟨P, hP⟩ := Compactness.formula
  have t : CompatibleTraces g.leftTube b.left :=
    ⟨mat_gaugeTrace h.glue.regular_leftTube h.bundle.left, dLie_gaugeTrace h.glue.regular_leftTube h.bundle.left _⟩
  have t' : CompatibleTraces g.rightTube b.right :=
    ⟨mat_gaugeTrace h.glue.regular_rightTube h.bundle.right, dLie_gaugeTrace h.glue.regular_rightTube h.bundle.right _⟩
  have s := splice h
    (gaugeTrace_pullGG_left h.glue h.bundle)
    (gaugeTrace_pullGG_right h.glue h.bundle)
  exact ⟨s, frame P, sound h.left t hP, sound h.right t' hP⟩

omit [MeasurableSpace X] [BorelSpace X] [HasBoundaryCharts X ⊤] [MeasurableSpace L] [BorelSpace L] [HasBoundaryCharts L ⊤] [MeasurableSpace R] [BorelSpace R] [HasBoundaryCharts R ⊤] in
/-- The closed framed problem, with gauge group cut on components,
matches the transmission problem for the pair. -/
theorem _root_.OAI.Yamabe.TorusCap.Boundary.Cutting.match_of_glue (h : GluingCompatible g b q)
    {G : Type} [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
    [Hilbertizable (Lie G)]
    (incl : G →G SobolevGaugeGroup b.whole.bundle (gaugeOrder+2))
    (inj : Function.Injective incl)
    (bij : Function.Bijective incl.dLie)
    (lift : ∀ u : SobolevGaugeGroup b.whole.bundle (gaugeOrder+2),
      gaugeTrace g.tube b.whole (gaugeOrder+2) u ∈ connectedComponent 1 →
        ∃ v : G, incl v = u) :
    Match
      ((collarProblem g.tube b.whole q).cut incl)
      ((collarProblem g.leftTube b.left (leftEq g b.rotationBundle q)).prod
       (collarProblem g.rightTube b.right (rightEq g b.rotationBundle q)))
      (configurationSplitting g b (gaugeOrder+1))
      (fun v => gaugeSplitting g b (gaugeOrder+2) (incl v)) := by
  obtain ⟨s, _, sl, sr⟩ := windows h
  exact (s.cutCertificate sl sr incl inj bij.surjective lift).matching

end Yamabe.TorusCap.Boundary.Cutting.TransmissionProof

end

end

end OAI
