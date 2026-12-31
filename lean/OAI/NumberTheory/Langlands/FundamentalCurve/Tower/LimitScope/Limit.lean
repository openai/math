module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.LimitScope
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.LimitProof
import OAI.NumberTheory.Langlands.RankQuotClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Active
import OAI.NumberTheory.Langlands.FundamentalCurve.ProductClosureSecants
import OAI.NumberTheory.Langlands.FundamentalCurve.TowerAPI.TowerAPIClosure

/-! # Closure: secant limits -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

theorem LimitScope.proved {B : Base} [B.Valid] [B.R.NeutralTensor] (T : Tower B) [T.Valid] :
    T.LimitScope := by
  have := SecantAPI.proved
  have := ProductLawsAPI.proved
  have := TowerAPI.proved
  exact limitScope

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
