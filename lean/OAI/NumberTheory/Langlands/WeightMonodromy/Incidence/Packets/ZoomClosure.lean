module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.ZoomLaw
import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.ZoomTorch
/-!
# Closure for high-resolution incidence
-/

public section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Packets

theorem zoom_law [PNT.SharpChebotarev] (hr : Restr.RestrictionThm) : ZoomLaw := by
  exact zoom_result hr

end OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Packets
