module

public import OAI.NumberTheory.Vojta.Unbounded.LinearForms.JointRadical
public import OAI.NumberTheory.Vojta.Unbounded.Transfer.JacobianInequalities
import OAI.NumberTheory.Vojta.Unbounded.Switch.SeparatedJacobianBound
import OAI.NumberTheory.Vojta.Unbounded.Switch.SwitchPrinciple
import OAI.NumberTheory.Vojta.Unbounded.Switch.ElementaryInterpolation
import OAI.NumberTheory.Vojta.Unbounded.Switch.MonicInterpolation
import OAI.NumberTheory.Vojta.Unbounded.Switch.GeneratedJacobianBound
import OAI.NumberTheory.Vojta.Unbounded.Switch.ValuativeDomination
import OAI.NumberTheory.Vojta.Unbounded.Switch.RationalCharts

/-!
# Rational Jacobian bound from the joint radical estimate

Interpolation for elementary and monic coordinate changes extends the
separated bound to generated charts. Valuative domination then gives the
estimate on arbitrary rational charts.
-/

namespace OAI.NumberTheory.Vojta.Unbounded
open Switch

private theorem has_interpolation (s : Stage) : s.HasInterpolation := by
  intro ι _ _ x z d n hx hm
  by_cases h : n = 1
  · subst n
    exact interpolation_one hx hm
  · cases hm with
    | monic i p monic deg coeff => exact interpolation_monic i p monic deg coeff
    | _ => exact (h rfl).elim

/-- The joint radical estimate implies the Jacobian bound on rational targets. -/
public theorem rationalJacobianBound_of_jointRadical (hj : LinearForms.JointRadicalBound) :
    RationalJacobianBound :=
  rationalJacobianBound_of_generated valuativeDomination fun s hc =>
    Stage.generatedJacobianBound (separatedJacobianBound hj s hc) (s.canSwitch hc) (has_interpolation s)

end OAI.NumberTheory.Vojta.Unbounded
