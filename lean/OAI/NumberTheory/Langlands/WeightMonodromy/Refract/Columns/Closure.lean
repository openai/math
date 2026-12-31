module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Refract.Columns.Statement
import OAI.NumberTheory.Langlands.WeightMonodromy.Refract.Columns.Finish
import OAI.NumberTheory.Langlands.Period.MonodromyClosure

/-!
# Closure: crystalline columns
-/

public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Refract.Columns

open scoped ArithmeticGeometry.Langlands.FF.Canonical Period.Canonical

theorem results : Results := by
  exact modulo_monodromy

end OAI.NumberTheory.Langlands.WeightMonodromy.Refract.Columns
