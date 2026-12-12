module

public import OAI.NumberTheory.Vojta.Geometry.Height.ClosedPointBound
import OAI.NumberTheory.Vojta.Geometry.RationalReduction
import OAI.NumberTheory.Vojta.Geometry.Jacobian.IntegerBound

/-!
# Assembly of the closed-point bound

The extension to algebraic points is in
`OAI.NumberTheory.Vojta.Geometry.AlgebraicPoint.TruncatedBoundOfClosedPoints`.
-/

namespace OAI.NumberTheory.Vojta.Geometry

/-- Theorem A (closed-point formulation). -/
public theorem closedPointTruncatedBound : ClosedPointTruncatedBound :=
  closedPointBound_of_integerJacobian Jacobian.integerJacobianBound

end OAI.NumberTheory.Vojta.Geometry
