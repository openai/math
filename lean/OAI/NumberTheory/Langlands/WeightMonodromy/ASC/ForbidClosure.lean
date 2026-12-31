module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Arena
import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Run.Stop
import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Discharge.Collect
import OAI.NumberTheory.Langlands.LovaszConcave
import OAI.NumberTheory.Langlands.PNT.ClosureThetaIntegral

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC

public theorem forbid : Forbid := by
  have := PNT.thetaIntegral
  apply Run.stop
  apply Discharge.return_bound
  intro S X A D F G hF hG
  exact D.lovasz_superadd hF hG

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC
