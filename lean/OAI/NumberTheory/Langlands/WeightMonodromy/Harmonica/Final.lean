module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Frequency.Theorem
public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Result
public import OAI.NumberTheory.Langlands.PNT.PNTSharpChebotarev
import OAI.NumberTheory.Langlands.WeightMonodromy.Harmonica.Practiced
import OAI.NumberTheory.Langlands.WeightMonodromy.Harmonica.ChartingClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.Harmonica.PeaksFinal

/-!
# Returning to uniform frequencies

Relative closure; see Jaw for final theorem.
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Harmonica

public theorem reconcileRestr [PNT.SharpChebotarev] (hr : Restr.RestrictionThm) :
    Frequency.DGeneral := by
  exact practiced (chart_theorem hr) peaks

end OAI.NumberTheory.Langlands.WeightMonodromy.Harmonica
