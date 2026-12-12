module

public import OAI.NumberTheory.Vojta.Geometry.InvariantTheory.TensorInvariants
public import OAI.NumberTheory.Vojta.Geometry.Slope.TangentTensorCriterion
import OAI.NumberTheory.Vojta.Geometry.Slope.TensorReduction
import OAI.NumberTheory.Vojta.Geometry.Slope.TensorSlopeBound
import OAI.NumberTheory.Vojta.Geometry.Slope.TangentSlopeBound

/-!
Tensor bound from invariant theory and dlog isometry.
-/

namespace OAI.NumberTheory.Vojta.Geometry

public theorem tensorBound (git : InvariantTheory.TensorPrinciple) (iso : DlogIsometry) : TensorBound :=
  tensorReduction (slopeInequality git) (tangentBound_of_transfer iso)

end OAI.NumberTheory.Vojta.Geometry
