module

public import OAI.NumberTheory.Langlands.WeightMonodromy.WeightMonodromy
public import OAI.NumberTheory.Langlands.WeightMonodromy.GoodPrimeTheorem
public import OAI.NumberTheory.Langlands.WeightMonodromy.AwayTheorem
public import OAI.NumberTheory.Langlands.ComparisonAPI

/-!
# Shared interface bundling several major results

For efficient assembly of large proof closures.
-/

public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy

class Spine [PeriodRings] [LocalWDData] : Prop where
  wt : GlobalWeightMonodromy
  good : GoodPrimeTheorem
  away : AwayTheorem
  comparison : ExactComparison

attribute [instance] Spine.wt Spine.good Spine.away Spine.comparison

end OAI.NumberTheory.Langlands.WeightMonodromy
