module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Harmonica.Chart
public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Result
public import OAI.NumberTheory.Langlands.PNT.PNTSharpChebotarev
import OAI.NumberTheory.Langlands.WeightMonodromy.Harmonica.Charting.Assembly
import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Packets.ZoomClosure

/-!
# Frequency incidence
-/

public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Harmonica

theorem chart_theorem [PNT.SharpChebotarev] (hr : Restr.RestrictionThm) :
    ChartTheorem := by
  exact Charting.chart_of_zoom (Incidence.Packets.zoom_law hr)

end OAI.NumberTheory.Langlands.WeightMonodromy.Harmonica
