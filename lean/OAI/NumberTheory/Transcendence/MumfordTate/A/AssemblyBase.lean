module

public import OAI.NumberTheory.Transcendence.MumfordTate.A.QEPIReduce
public import OAI.NumberTheory.Transcendence.Geo.SA.BettiPull
public import OAI.NumberTheory.Transcendence.Geo.Deligne.PeriodOps
import OAI.NumberTheory.Transcendence.Eff.Exact

/-! # Miscellaneous assembly steps -/

public section

namespace OAI.NumberTheory.Transcendence.Effective

theorem QCellBasic.assemblyStep [AnSA] [CellAPI] [FullMapAPI]
    [Geo.Comparison] : QCellBasic where
  embeds := by esa_eff
  esa := by esa_eff
  pull := by eff
  base := by eff
  natural i f y := Cell.period_pullD _ i f y

end OAI.NumberTheory.Transcendence.Effective
