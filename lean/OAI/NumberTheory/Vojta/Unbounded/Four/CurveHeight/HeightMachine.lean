module

public import OAI.NumberTheory.Vojta.Unbounded.Four.CurveHeight.HeightProperties
public import OAI.NumberTheory.Vojta.Unbounded.Four.FunctionField.DivisorBounds
import OAI.NumberTheory.Vojta.Unbounded.Four.CurveHeight.Positivity
import OAI.NumberTheory.Vojta.Unbounded.Four.CurveHeight.Radical
import OAI.NumberTheory.Vojta.Unbounded.Four.CurveHeight.Evaluation

/-!
# Curve height machine

The divisor height satisfies the curve height axioms.
-/

namespace OAI.NumberTheory.Vojta.Unbounded.Four

public theorem heightMachine [FunctionFieldTheory] : HeightMachine where
  divHt_nonneg := CurveHeight.divHt_nonneg
  divHt_lineDiv := CurveHeight.divHt_lineDiv
  divHt_poles := CurveHeight.divHt_poles
  divHt_divs := CurveHeight.divHt_divs
  divHt_equiv := CurveHeight.divHt_equiv
  divHt_lower := CurveHeight.divHt_lower
  rad_compare := CurveHeight.rad_compare
  rad_compare_save := CurveHeight.rad_compare_save
  res_mem := CurveHeight.res_mem

end OAI.NumberTheory.Vojta.Unbounded.Four
