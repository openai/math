module

public import OAI.NumberTheory.Langlands.WeightMonodromy.WaveReady
import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Closure
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.WildFinal
import OAI.NumberTheory.Langlands.PNT.ClosureSharpChebotarev

public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy

theorem waveReady : WaveReady := by
  have := PNT.sharpChebotarev
  exact ⟨Restr.wildRestrictionThm, Incidence.incidence⟩

end OAI.NumberTheory.Langlands.WeightMonodromy
