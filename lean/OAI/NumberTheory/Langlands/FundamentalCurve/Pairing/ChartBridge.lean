module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Bridge
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Metering.Enabled
public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.Funded
public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.BoardSub

/-! # Chart substitution gives a bridge -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing

open CategoryTheory Sites Forms

variable {k : Type} [Field k] {n n' : ℕ} {K : Kit k}
variable {res sep : Bool} {A : (K.ord n').c ⟶ (K.ord n).c}

namespace Metering.Enabled

variable [Points k] {m : Metering K} (e : m.Enabled)
include e

theorem bridge_origin :
    Bridge (K.g.origin _) (K.full (K.ord n)) m
      (K.g.origin _) (K.full (K.ord n')) m
      (K.g.diagram.map A) (K.route A) := by
  refine ⟨K.g.originSub (K.g.plan A), ?_⟩
  rw [show (baseMap _).unop = _ from congrArg CommAlgCat.ofHom (K.g.coeff_originSub _)]
  exact e.record _

theorem bridge_board :
    Bridge (K.g.board res sep _) (K.full (K.ord n)) m
      (K.g.board res sep _) (K.full (K.ord n')) m
      ((K.g.curve res).sub sep A) (K.route A) := by
  refine ⟨K.g.boardSub (K.g.plan A), ?_⟩
  rw [show (baseMap _).unop = _ from congrArg CommAlgCat.ofHom (K.g.coeff_boardSub _)]
  exact e.record _

end Metering.Enabled

theorem board_funded
    {U : Deco.Family ((K.g.curve res).stage sep (K.ord n).c)}
    {U' : Deco.Family ((K.g.curve res).stage sep (K.ord n').c)}
    (a : U.Mapping U' ((K.g.curve res).sub sep A))
    (h : K.g.Funded K.s (AlgHom.id _ _) (U.dec (K.g.board res sep _))) :
    K.g.Funded K.s (AlgHom.id _ _) (U'.dec (K.g.board res sep _)) := by
  let r := K.g.plan A
  exact h.map ((U.hom (K.g.boardSub r)).comp (a _)) r
    (K.g.coeff_boardSub (res := res) (sep := sep) _).symm

theorem stack_funded {U : Deco.Family (K.g.stack (K.ord 1).c)}
    (h : K.g.Sponsored K.s (U.dec (K.g.origin _))) :
    K.g.Funded K.s (AlgHom.id _ _) (U.dec (K.g.origin _)) := by
  refine h.funded fun r => ?_
  have hi := U.hom ((K.g.stage _).recordChart.step r)
  rw [Record.Chart.base_step] at hi
  exact hi

theorem curve_funded {U : Deco.Family ((K.g.curve res).stage sep (K.ord 1).c)}
    (h : K.g.Sponsored K.s (U.dec (K.g.board res sep _))) :
    K.g.Funded K.s (AlgHom.id _ _) (U.dec (K.g.board res sep _)) := by
  refine h.funded fun r => ?_
  rw [← K.g.coeff_boardRow (res := res) (sep := sep)]
  exact U.hom _

end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing
