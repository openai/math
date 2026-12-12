module

public import OAI.NumberTheory.Transcendence.CurvePeriods.Geometry.Results
public import OAI.NumberTheory.Transcendence.Arith.Gauge.NF
import OAI.NumberTheory.Transcendence.CurvePeriods.Geometry.Wedge
import OAI.NumberTheory.Transcendence.CurvePeriods.Geometry.Joint

/-! # The polygon theorem

Assembly steps, conditional only on the Arith adelic minima laws.
For the box count see BoxCount.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

variable [Arith.Gauge.MinkowskiLaws.{0,0}]

theorem PolygonTheorem.assemblyStep : PolygonTheorem where
  equivs _ :=
    ⟨⟨JointSubspace.allGeneric, AllGeneric.joint⟩,
      ⟨AllGeneric.allConverge, fun h d _ A hA => (h d A hA).generic⟩⟩
  individual _ _ := TestSystem.HasLimits.polygon
  realizes A t := A.realizes t
  attained A t := A.attained t

theorem GeometryResults.assemblyStep : GeometryResults where
  polygon := PolygonTheorem.assemblyStep
  stableHull _ := TestSystem.Converges.stableHull
  retract := TestSystem.Converges.retract
  semistable := semistable_witness
  minimum_mono A t := A.minimum_mono t
  shortest A t := A.shortest t
  minimizing A t := A.minimizing t
  minsum A := A.minsum
  representative A := A.representative
  profile A := A.profile
  divergence A := A.divergence
  wedge B k := B.wedge k
  wedge_min B k := B.wedge_min k

end OAI.NumberTheory.Transcendence.CurvePeriods
