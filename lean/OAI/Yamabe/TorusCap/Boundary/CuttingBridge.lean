module
public import OAI.Yamabe.Manifolds.Boundary
public import OAI.Yamabe.NormedInstances.Basic
public import OAI.Yamabe.TorusCap.Boundary.CollarRestrictionDefinitions
public import OAI.Yamabe.TorusCap.Boundary.CollarEquations
public import OAI.Yamabe.TorusCap.BoundaryGaugeProblem
public import OAI.Yamabe.TorusCap.Boundary.CuttingData
import OAI.Yamabe.TorusCap.Boundary.CuttingSplice
import OAI.Yamabe.TorusCap.Boundary.CuttingCertificate
import OAI.Yamabe.TorusCap.Boundary.CompactnessFormula
import OAI.Yamabe.TorusCap.Boundary.CollarRestriction
import OAI.Yamabe.Gauge.FramedTrace

namespace OAI

/-!
# Matching the framed gauge problems across a torus

The two restrictions of a global gauge transformation have the same boundary trace.
For compatible collars, `match_of_glue` uses the collar equation and the splitting
maps to match the closed framed problem with the product of the two cut problems.
The subgroup on the closed side must induce an isomorphism of Lie algebras and
include all transformations whose seam trace lies in the identity component.
-/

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

omit [HasBoundaryCharts X ⊤] [HasBoundaryCharts L ⊤] [HasBoundaryCharts R ⊤] ER [MeasurableSpace X] [BorelSpace X] [MeasurableSpace L]
    [BorelSpace L] [NormedAddCommGroup ER] [NormedSpace ℝ ER] [FiniteDimensional ℝ ER] [Model R
    ER] [MeasurableSpace R] [T2Space R] [SecondCountableTopology R] [LocallyCompactSpace R]
    [BorelSpace R] [Unparameterized R] [RegularModel R ⊤] [CompactSpace R] [DimensionLEFour ER] [Fact (b.right.bundle.Regular ⊤)] in
theorem gaugeTrace_pullGG_left (hg : g.Regular) (hb : b.Compatible g)
    {m : ℕ} [HighOrder m] (u : SobolevGaugeGroup b.whole.bundle m) :
    gaugeTrace g.leftTube b.left m ((leftRestriction g b).pullbackGauge m u) = gaugeTrace g.tube b.whole m u := by
  refine GaugeTrace.ext fun y => ?_
  rw [gaugeTrace_apply hg.regular_leftTube hb.left, gaugeTrace_apply hg.tube hb.whole,
    gaugePointwiseTrace_pullGG_left hg hb]

omit [HasBoundaryCharts X ⊤] [HasBoundaryCharts L ⊤] [HasBoundaryCharts R ⊤] EL [MeasurableSpace X] [BorelSpace X] [NormedAddCommGroup
    EL] [NormedSpace ℝ EL] [FiniteDimensional ℝ EL] [Model L EL] [MeasurableSpace L] [T2Space L]
    [SecondCountableTopology L] [LocallyCompactSpace L] [BorelSpace L] [Unparameterized L] [RegularModel L ⊤]
    [CompactSpace L] [DimensionLEFour EL] [MeasurableSpace R] [BorelSpace R] [Fact (b.left.bundle.Regular ⊤)] in
theorem gaugeTrace_pullGG_right (hg : g.Regular) (hb : b.Compatible g)
    {m : ℕ} [HighOrder m] (u : SobolevGaugeGroup b.whole.bundle m) :
    gaugeTrace g.rightTube b.right m ((rightRestriction g b).pullbackGauge m u) = gaugeTrace g.tube b.whole m u := by
  refine GaugeTrace.ext fun y => ?_
  rw [gaugeTrace_apply hg.regular_rightTube hb.right, gaugeTrace_apply hg.tube hb.whole,
    gaugePointwiseTrace_pullGG_right hg hb]

omit [HasBoundaryCharts X ⊤] [HasBoundaryCharts L ⊤] [HasBoundaryCharts R ⊤] [MeasurableSpace X] [BorelSpace X] [MeasurableSpace L]
    [BorelSpace L] [MeasurableSpace R] [BorelSpace R] in
/-- The closed framed problem, with gauge group cut on components,
matches the pair of transmission problems. -/
theorem match_of_glue (h : GluingCompatible g b q)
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
  obtain ⟨P, hP⟩ := Compactness.formula
  have t : CompatibleTraces g.leftTube b.left :=
    ⟨mat_gaugeTrace h.glue.regular_leftTube h.bundle.left, dLie_gaugeTrace h.glue.regular_leftTube h.bundle.left _⟩
  have t' : CompatibleTraces g.rightTube b.right :=
    ⟨mat_gaugeTrace h.glue.regular_rightTube h.bundle.right, dLie_gaugeTrace h.glue.regular_rightTube h.bundle.right _⟩
  have s := splice h
    (gaugeTrace_pullGG_left h.glue h.bundle)
    (gaugeTrace_pullGG_right h.glue h.bundle)
  have cut := s.cutCertificate
    (sound h.left t hP)
    (sound h.right t' hP)
    incl inj bij.surjective lift
  exact cut.matching

end Yamabe.TorusCap.Boundary.Cutting

end
end
end OAI
