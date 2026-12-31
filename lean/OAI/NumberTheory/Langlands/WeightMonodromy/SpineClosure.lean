module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Spine
public import OAI.NumberTheory.Langlands.LocalWD.Canonical.GeoClosure
public import OAI.NumberTheory.Langlands.Period.Closure
import OAI.NumberTheory.Langlands.WeightMonodromy.Main
import OAI.NumberTheory.Langlands.WeightMonodromy.AwayFinal
import OAI.NumberTheory.Langlands.WeightMonodromy.ExactClosure

public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy

open scoped Period.Canonical LocalWD.Canonical

theorem spine : Spine := by
  exact ⟨weightMonodromy, goodPrimeTheorem, awayTheorem, exactComparison⟩

end OAI.NumberTheory.Langlands.WeightMonodromy
