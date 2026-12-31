module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.ClusterScope
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.ClusterProof
import OAI.NumberTheory.Langlands.RankQuotClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.ProductClosureSecants
import OAI.NumberTheory.Langlands.FundamentalCurve.CompletionClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveSCClosure

/-! # Closure: cluster subsequences -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

theorem ClusterScope.proved {B : Base} [B.Valid] [B.R.NeutralTensor] (T : Tower B) [T.Valid] :
    T.ClusterScope := by
  have := SecantAPI.proved
  have := TowerCompletionAPI.proved
  have := haveSC
  exact clusterScope

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
