module

public import OAI.NumberTheory.Vojta.Geometry.Height.ClosedPointBound
public import OAI.NumberTheory.Vojta.Geometry.Jacobian.IntegerCriterion
import OAI.NumberTheory.Vojta.Geometry.Boundary.TruncatedCosts
import OAI.NumberTheory.Vojta.Geometry.ArithmeticLimit.Jacobian
import OAI.NumberTheory.Vojta.Geometry.Slope.TangentTensorBound
import OAI.NumberTheory.Vojta.Geometry.InvariantTheory.TensorCertificate
import OAI.NumberTheory.Vojta.Geometry.LogDifferential.Isometry
import OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.BoundedDegree
import OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.ClosedPointEstimate
import OAI.NumberTheory.Vojta.Geometry.Logarithmic.LocalFormula
import OAI.NumberTheory.Vojta.Geometry.Logarithmic.Discrepancy
import OAI.NumberTheory.Vojta.Geometry.Height.HeightAndCounting

/-!
# Reduction to rational targets

The rational log-Jacobian estimate yields the bounded-degree estimate through
an arithmetic limit and the slope inequality for tangent tensors.
-/

namespace OAI.NumberTheory.Vojta.Geometry

/-- From the Jacobian bound on rational targets to Theorem A (closed-point formulation). -/
public theorem closedPointBound_of_integerJacobian
    (h : Jacobian.IntegerJacobianBound) : ClosedPointTruncatedBound :=
  have rational : Boundary.RationalLogJacobianBound := Boundary.rational h
  have tensor : TensorBound := tensorBound InvariantTheory.tensorPrinciple dlogIsometry
  have nf : ArithmeticJacobian.BoundedDegreeJacobianBound :=
    ArithmeticJacobian.boundedDegreeJacobianBound dlogIsometry (arithLimitTheorem rational) tensor
  ArithmeticJacobian.Bridge.closedPointBound_of_jacobian heightSpec countSpec
    canonicalSpec chartGeneratorThm nf

end OAI.NumberTheory.Vojta.Geometry
