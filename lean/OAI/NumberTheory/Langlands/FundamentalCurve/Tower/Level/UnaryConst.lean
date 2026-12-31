module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.WindowUnary
public import OAI.NumberTheory.Langlands.FundamentalCurve.SourceAPI

/-! The constant subsystem, in sample terms. -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

variable [LevelSourceAPI]
variable {B : Base} [B.Valid] [B.R.NeutralTensor] {T : Tower B} [T.Valid]
  [SecondCountableTopology T.K] (L : T.Level) {X : B.R.N}

theorem const_iff (p : L.unary.pred X) :
    L.constants.mem p ↔ (B.R.ofN X).Clear (L.D.sub.incl p) := by
  rw [mem_constants]
  constructor
  · intro hp
    refine L.sample_action.clear_of_fixed
      ((L.mem_iff_core _).mp (L.D.sub.incl_mem p)) fun z => ?_
    rw [← L.eval_eq_act, L.D.eval_incl, hp]
  · intro hp z
    apply L.D.sub.incl.injective
    rw [← L.D.eval_incl, L.eval_eq_act]
    exact L.sample_action.act_clear X.property hp z

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
