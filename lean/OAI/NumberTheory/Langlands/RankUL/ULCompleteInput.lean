module

public import OAI.NumberTheory.Langlands.RankUL.ULRankLimit
import OAI.NumberTheory.Langlands.RankPP.RankComplete
import OAI.NumberTheory.Langlands.RankLimit.RankLimitComplete

/-!
# Completeness of rank ultraproducts with complete inputs

Compare ULComplete for completeness with a countably incomplete ultrafilter
and arbitrary inputs.
-/

public section

namespace OAI.NumberTheory.Langlands.RankUL

open Filter

variable {C : Ac} {I : Type*} {U : UFrame I} {S : I → RankPP C ℝ} {T : RankPP C ℝ}
    {c : I → ℝ} [∀ i, (S i).Complete]

theorem complete_of_complete (Q : RankPP.UL U S T) : T.Complete := by
  constructor
  intro X
  have := (Q.rankLimit X).rankCC Q.surj
  exact RankMetric.completeSpace _

theorem scaled_complete_of_complete (Q : RankUL U (fun i => c i • (S i).len) T)
    (hc : ∀ᶠ i in U.f, 0 ≤ c i) : T.Complete := by
  constructor
  intro X
  have := (Q.scaledRankLimit hc X).rankCC Q.surj
  exact RankMetric.completeSpace _

end OAI.NumberTheory.Langlands.RankUL
