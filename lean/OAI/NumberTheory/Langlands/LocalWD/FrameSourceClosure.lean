module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Lift.FrameSource
public import OAI.NumberTheory.Langlands.Period.Closure
public import OAI.ArithmeticGeometry.Langlands.FF.Canonical.Closure
import OAI.ArithmeticGeometry.Langlands.PlusSt.Source
import OAI.NumberTheory.Langlands.Period.Canonical.HTClosure
import OAI.NumberTheory.Langlands.Period.MonodromyClosure

/-!
# Comparison matrices for P7 lifting

Wiring.
-/

public section

open scoped OAI.ArithmeticGeometry.Langlands.FF.Canonical OAI.NumberTheory.Langlands.Period.Canonical

namespace OAI.NumberTheory.Langlands.LocalWD

open ArithmeticGeometry.Langlands WeightMonodromy

theorem frameSource : Lift.FrameSource := by
  exact PlusSt.frameSource

end OAI.NumberTheory.Langlands.LocalWD
