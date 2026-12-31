module

public import OAI.NumberTheory.Langlands.FundamentalCurve.StrongMask
import OAI.NumberTheory.Langlands.FundamentalCurve.VTape.Mesh.MaskProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ClosureKernel
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ChargeTensorClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.ChargeTensorNeutral

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith

/-- Mask closure. -/
public theorem StrongMaskGeometry.proved : StrongMaskGeometry := by
  let := KernelAPI.proved
  let := ChargeTensorAPI.proved
  exact VTape.Mesh.strongMaskGeometry (fun _ _ => Arith.Bundle.capacity_tensor_le)

public theorem MaskGeometry.proved : MaskGeometry := by
  have := StrongMaskGeometry.proved
  exact maskGeometry_of_strong

end OAI.NumberTheory.Langlands.FundamentalCurve
