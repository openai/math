module

public import OAI.NumberTheory.Langlands.WeightMonodromy.LT.Brisk
import OAI.NumberTheory.Langlands.WeightMonodromy.Harmonica.Jaw
import OAI.NumberTheory.Langlands.WeightMonodromy.LT.AwayFinal

/-! # Closure for all a in thm:smooth -/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.LT

public theorem brisk_final : Brisk := by
  exact Brisk.of_D smooth_final Harmonica.reconcile

end OAI.NumberTheory.Langlands.WeightMonodromy.LT
