module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Supply
import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Signal.Portico

/-! Capsule supply proved over ED primitives. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
open Signal ED Torsion Code

public theorem supply [Division] [TorsionData] [Phases] [UnaryLaws] [TorsionLaws] [PhaseLaws] :
    Supply where
  capsules := by
    intro N _ _ _ _ _ _ _ _ W _ h δ hδ
    obtain ⟨X,g,hx,hg⟩ := h.grid Unit (r:=1) zero_lt_one
    obtain ⟨c,j,hc⟩ := h.joint hg hg
    have hp : 0 < len N X := by simp [hx]
    let q : Portico X X := ⟨g,g,c,j⟩
    exact ⟨_,_,q.good hp hp hc,q.test hδ⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
