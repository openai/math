module

public import OAI.Yamabe.Monopole.SpinGauge
public import OAI.Yamabe.Dirac.Symbol

namespace OAI

set_option autoImplicit false
set_option maxSynthPendingDepth 8
open scoped Yamabe.NormedInstances

@[expose] public noncomputable section

namespace Yamabe.Index

open Monopole

/-- (Square) Clifford representation for the combined group. -/
abbrev SymbolData (E F : Type)
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :=
  Dirac.CliffordPair SpinGaugeGroup.rotRep E F

end Yamabe.Index

end

end OAI
