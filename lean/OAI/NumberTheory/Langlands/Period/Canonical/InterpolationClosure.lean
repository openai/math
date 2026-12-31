module

public import OAI.NumberTheory.Langlands.Period.Closure
public import OAI.NumberTheory.Langlands.PeriodPair
public import OAI.ArithmeticGeometry.Langlands.FF.Interpolation.InterpolationAPI
import OAI.NumberTheory.Langlands.Period.Build.Affine
import OAI.ArithmeticGeometry.Langlands.PeriodRR.InterpolationCore
import OAI.ArithmeticGeometry.Langlands.FF.ExtensionClosure

/-!
# Closure for interpolation

Obtain the pair extension property and interpolation.
-/

public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.Period.Canonical

open ArithmeticGeometry.Langlands

open scoped FF.Canonical

scoped instance pairExtension : PeriodPairExtension := by
  exact Build.pairExtension

scoped instance interpolation : FF.Interpolation := by
  exact PeriodRR.proveInterpolation

end OAI.NumberTheory.Langlands.Period.Canonical
