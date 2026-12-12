module

public import OAI.Yamabe.TorusCap.Boundary.CuttingBridge
public import OAI.Yamabe.TorusCap.Boundary.OrientedMatching
import OAI.Yamabe.TorusCap.Boundary.OrientedCut
import OAI.Yamabe.TorusCap.Boundary.CollarRestriction
import OAI.Yamabe.TorusCap.CollarGauge.GaugeProblemValidity

/-!
The signed closed count agrees with the count for the matching problem on a pair of pieces
with compatible polarizations.
-/

namespace OAI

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

omit [MeasurableSpace X] [BorelSpace X] [HasBoundaryCharts X ⊤] [MeasurableSpace L]
    [BorelSpace L] [MeasurableSpace R] [BorelSpace R] in
/-- Matching of signed degrees between closed framed and transmission problems,
with an open-subgroup gauge cut containing all gauges whose trace is in
the identity component. See also `match_of_glue` (absolute degree). -/
theorem orientedMatching_of_glue (h : GluingCompatible g b q)
    (U : OpenSubgroup (SobolevGaugeGroup b.whole.bundle (gaugeOrder+2)))
    (lift : ∀ u : SobolevGaugeGroup b.whole.bundle (gaugeOrder+2),
      gaugeTrace g.tube b.whole (gaugeOrder+2) u ∈ connectedComponent 1 → u ∈ U)
    ⦃jpG : ComplexStructure (Lie traceAction.GaugeGroup)⦄ ⦃jpTr : ComplexStructure traceAction.TraceSpace⦄
    (jc : (collarProblem g.tube b.whole q).ComplexData jpG jpTr)
    (jl : (collarProblem g.leftTube b.left (leftEq g b.rotationBundle q)).ComplexData jpG jpTr)
    (jr : (collarProblem g.rightTube b.right (rightEq g b.rotationBundle q)).ComplexData jpG jpTr)
    (jg : ∀ ξ, (gaugeSplitting g b (gaugeOrder+2)).dLie (jc.gaugeStructure ξ) =
      (jl.prod jr).gaugeStructure ((gaugeSplitting g b (gaugeOrder+2)).dLie ξ))
    (jx : ∀ v, (configurationSplitting g b (gaugeOrder+1)).contLinear (jc.fieldStructure v) =
      (jl.prod jr).fieldStructure ((configurationSplitting g b (gaugeOrder+1)).contLinear v))
    (jy : ∀ y, outputSplitting g b gaugeOrder (jc.equationStructure y) = (jl.prod jr).equationStructure (outputSplitting g b gaugeOrder y))
    (right : ∃ z, (collarProblem g.rightTube b.right (rightEq g b.rotationBundle q)).equation z = 0 ∧ jr.ComplexLinearAt z) :
    OrientedMatching
      ((collarProblem g.tube b.whole q).cut U.inclG)
      ((collarProblem g.leftTube b.left (leftEq g b.rotationBundle q)).prod
       (collarProblem g.rightTube b.right (rightEq g b.rotationBundle q)))
      (configurationSplitting g b (gaugeOrder+1)) (jc.cut U) (jl.prod jr) := by
  obtain ⟨s, _, hl, hr⟩ := TransmissionProof.windows h
  exact s.orientedMatching hl hr U lift jc jl jr
    (collarProblem_good h.left) (collarProblem_good h.right) jg jx jy right

end Yamabe.TorusCap.Boundary.Cutting

end

end

end OAI
