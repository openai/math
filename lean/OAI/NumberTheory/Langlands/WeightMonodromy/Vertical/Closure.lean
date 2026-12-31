module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Vertical.Spread
public import OAI.NumberTheory.Langlands.DiscriminantBound
public import OAI.NumberTheory.Langlands.WeightMonodromy.WaveReady
import OAI.NumberTheory.Langlands.WeightMonodromy.Vertical.Glue

/-! Vertical scenes closure. -/

public section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Vertical

variable [PNT.DiscBound] [WaveReady]

theorem api : API := by
  exact api_of WaveReady.restrict WaveReady.incidence

theorem spreadAPI : SpreadAPI := by
  exact spreadAPI_of WaveReady.restrict WaveReady.incidence

end OAI.NumberTheory.Langlands.WeightMonodromy.Vertical
