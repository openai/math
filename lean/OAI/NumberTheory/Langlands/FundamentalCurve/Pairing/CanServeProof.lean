module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.CanServe
import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Workshop.Serve
import OAI.NumberTheory.Langlands.FundamentalCurve.ProveRules
import OAI.NumberTheory.Langlands.FundamentalCurve.Game.ProveVisible
import OAI.NumberTheory.Langlands.FundamentalCurve.Prove

/-! # Service closure -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing

variable {k : Type} [Field k] [Forms.Points k]

public theorem canServe [Forms.HaveComponent k] : CanServe k where
  stack w h := by
    have := w.enabled.valid.play
    exact w.serve_stack h h.orderRules (h.sees w.enabled.valid.op w.localizes)
      (h.setupRules h.orderRules)
  curve w h := by
    have := w.enabled.valid.play
    exact w.serve_curve h h.orderRules (h.seesCurve w.enabled.valid.op w.localizes)
      (h.setupRules h.orderRules)

end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing
