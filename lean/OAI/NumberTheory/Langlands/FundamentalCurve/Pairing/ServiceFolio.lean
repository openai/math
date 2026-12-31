module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Service
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.ChartFolio
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.ChartBridge
public import OAI.NumberTheory.Langlands.FundamentalCurve.HubCutoff

/-! # Chart valuation and descent -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing
open CategoryTheory Sites Forms HeckeLFunctions Lift

variable {k : Type} [Field k] [Points k]

variable {K : Kit k} [ContinuousConstSMul K.G.Z K.G.Pt]
variable {m : Metering K} {o : K.G.Retained}

variable [CanRate k]

theorem StackService.folio (h : StackService m o) :
    Folio (K.g.xSetup K.s o) (K.g.xSetup K.s o) (.id _)
      (K.g.origin _) (K.full (K.ord 1)) m := by
  have : (K.g.xSetup K.s o).Good := h.setup.good _
  exact Folio.stack h.enabled (.stack (stack_funded h.authorized.sponsored)
    (Orders.visCut_of_visible h.sees.xVisible)) h.orders.xOK.brackets

namespace CurveService

variable (h : CurveService m o)
include h

theorem folio :
    Folio (K.g.cSetup false K.s o) (K.g.cSetup true K.s o) (K.g.relaxStage true _)
      (K.g.board true true _) (K.full (K.ord 1)) m := by
  have hr r : Ready (K.g.cSetup r K.s o) (K.g.board r true _) (K.full (K.ord 1)) :=
    .board (curve_funded (h.authorized _).sponsored)
      (Orders.visCut_of_visible (h.sees.yVisible r true))
  have := h.setup.cGood false o
  have := h.setup.cGood true o
  have := h.tubeLaw
  exact Folio.curve h.enabled h.playable (h.setup.cRelax o)
    (hr _) (h.orders.yOK ..).brackets
    (hr _) (h.orders.yOK ..).brackets
    (Kit.hubCutoff_unary h.orders h.sees)

theorem powerFolio (P : Permission K.G.Z) :
    Folio (K.g.powerSetup false K.s o P) (K.g.powerSetup true K.s o P)
      (K.g.relaxStage true _) (K.g.board true true _) (K.full (K.ord P.n)) m := by
  have : NeZero P.n := ⟨P.pos.ne'⟩
  have hr r : Ready (K.g.powerSetup r K.s o P) (K.g.board r true _) (K.full (K.ord P.n)) :=
    .board (board_funded (h.setup.powerCoord r o P 0).mapping
        (curve_funded (h.authorized _).sponsored))
      (h.sees.powerVisCut r true P)
  have := h.setup.powerGood false o P
  have := h.setup.powerGood true o P
  have := h.tubeLaw
  exact Folio.curve h.enabled h.playable (h.setup.powerRelax o P)
    (hr _) (h.orders.powerOK ..).brackets
    (hr _) (h.orders.powerOK ..).brackets
    (Kit.hubCutoff h.orders h.sees P)

end CurveService
end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing
