module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.ExactUpgrade
public import OAI.NumberTheory.Transcendence.MumfordTate.M.ExactDataTheorem
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.SysTheory
public import OAI.NumberTheory.Transcendence.MumfordTate.A.ModelKit

/-! # Assembly node: actual measurement data -/

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.Trellis
open Deep Curves

public theorem DataTheorem.assemblyStep
    [AbsoluteComparison] [ComparingModels] [SysTheory]
    [EtCellPBC.{0}] [SmoothGeneric] [Cover.Clopen]
    [Stage.EtScalarMarker] [Native] [ArchReady]
    (q : Monodromy) : DataTheorem := by
  have := ComparingModels.comparing comparisonPP
  exact result q

end OAI.NumberTheory.Transcendence.MumfordTate.M.Trellis
