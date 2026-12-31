module

public import OAI.NumberTheory.Langlands.Period.Closure
public import OAI.NumberTheory.Langlands.WeightMonodromy.PrimeScalar
import OAI.ArithmeticGeometry.Langlands.Geo.Canonical.Closure
import OAI.NumberTheory.Langlands.WeightMonodromy.AwayFinal
import OAI.NumberTheory.Langlands.Period.Canonical.HTClosure

/-!
# Absolute convergence supplement to Z:analytic
-/

public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy

open scoped Period.Canonical
open scoped ArithmeticGeometry.Langlands.Geo.Canonical LocalWD.Canonical

attribute [local instance] awayTheorem

theorem scalarAbsoluteTheorem : ScalarAbsoluteTheorem := by
  exact scalarAbsolute_of_awayTheorem

end OAI.NumberTheory.Langlands.WeightMonodromy
