module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.API
public import OAI.NumberTheory.Langlands.PNT.PNTSharpChebotarev
import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Assembly
import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Climate

/-!
# Closure: Frobenius incidence theorem

Complete over the sharp Chebotarev dependency.
-/

public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Incidence

theorem incidence [PNT.SharpChebotarev] : IncidenceTheorem := by
  refine ⟨PNT.chebC, ?_⟩
  intro _ _ _ _ _ _ hr _ _ _ _ hv hb _ le hl
  obtain ⟨_, h⟩ := hr.platform hv hb le hl
  exact h.works

end OAI.NumberTheory.Langlands.WeightMonodromy.Incidence
