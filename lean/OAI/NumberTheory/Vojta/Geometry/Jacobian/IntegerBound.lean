module

public import OAI.NumberTheory.Vojta.Geometry.Jacobian.IntegerCriterion
import OAI.NumberTheory.ABC.FiniteObstruction
import OAI.NumberTheory.Vojta.Geometry.JetCounting.LongJets
import OAI.NumberTheory.Vojta.Geometry.WittTransition.ImplicitCoordinates
import OAI.NumberTheory.Vojta.Geometry.WittTransition.RationalChart
import OAI.NumberTheory.Vojta.Geometry.Jacobian.ObstructionBound
import OAI.NumberTheory.Vojta.Geometry.Jacobian.AmbientBound

/-!
# Jacobian bound on rational targets

This combines the rational chart certificate and finite obstruction from §§2–5
of the paper.
-/

namespace OAI.NumberTheory.Vojta.Geometry.Jacobian

/-- Jacobian bound from Witt jets. -/
public theorem integerJacobianBound : IntegerJacobianBound :=
  have twist : RationalCertificate :=
    rationalCertificate implicitWittTransition Count.long_jets
  Ambient.bound twist (JetObstruction.arithmeticObstruction OAI.NumberTheory.ABC.finite_obstruction)

end OAI.NumberTheory.Vojta.Geometry.Jacobian
