module

public import OAI.NumberTheory.Vojta.Unbounded.Transfer.JacobianInequalities
import OAI.NumberTheory.Vojta.Unbounded.LinearForms.Bounds
import OAI.NumberTheory.Vojta.Unbounded.Switch.RationalJacobianBound
import OAI.NumberTheory.Vojta.Unbounded.Transfer.RelativeBound

namespace OAI.NumberTheory.Vojta.Unbounded

/-- The relative Jacobian inequality. -/
public theorem relativeJacobianBound : RelativeJacobianBound :=
  relativeJacobianBound_of_rationalJacobian (rationalJacobianBound_of_jointRadical LinearForms.jointRadicalBound)

end OAI.NumberTheory.Vojta.Unbounded
