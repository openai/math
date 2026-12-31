module

public import OAI.NumberTheory.Langlands.WeightMonodromy.PeriodBounds
public import OAI.NumberTheory.Langlands.WeightMonodromy.WeightMonodromy
public import OAI.NumberTheory.Langlands.Period.Closure
public import OAI.NumberTheory.Langlands.LocalWD.Canonical.GeoClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.FromPeriods
import OAI.NumberTheory.Langlands.WeightMonodromy.Components
import OAI.NumberTheory.Langlands.WeightMonodromy.Period.RawToWFinal
import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Final
import OAI.NumberTheory.Langlands.WeightMonodromy.AwayFinal

/-!
# Paper 7 Theorem A: Weight–monodromy
-/

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy

open scoped ArithmeticGeometry.Langlands.FF.Canonical Period.Canonical LocalWD.Canonical

public theorem periodBounds : PeriodBounds := by
  have := Period.rawToW
  exact periodBounds_of_pipeline Period.pipeline

public theorem weightMonodromy : GlobalWeightMonodromy := by
  have := goodPrimeTheorem
  have := awayTheorem
  have := periodBounds
  exact assemble_weightMonodromy

end OAI.NumberTheory.Langlands.WeightMonodromy
