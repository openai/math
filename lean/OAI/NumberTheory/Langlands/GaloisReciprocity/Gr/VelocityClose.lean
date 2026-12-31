module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Gr.Kit
import OAI.NumberTheory.Langlands.Tits.TitsTangent
import OAI.NumberTheory.Langlands.RankLimit.ScoreTightLimit
import OAI.NumberTheory.Langlands.RankLimit.ScoreLimitMoment
import OAI.NumberTheory.Langlands.ScoreWeak
import OAI.NumberTheory.Langlands.RankLimit.ScoreRepOps

/-!
# Velocity kit closure
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Gr

theorem velocityKit : VelocityKit := by
  refine {
    rep := ?_
    tangent := fun p ξ η => ⟨ξ.tendsto_tpair η p, _, ξ.tendsto_tangent_dist η p,
      ξ.tangent_dist_sq η p⟩
    upper := Bins.upper
  }
  intro _ _ _ _ _ _ _ _ _ _ R
  exact {
    has h := R.exists_rep_of_tight (by simpa [Bins.Approx, UFrame.STight] using! h)
    add h k := h.add k
    pair h k := by simpa using h.tendsto_pair k
    dist h k := by simpa using! h.tendsto_d2 k
    law h := by simpa using! h.hasScore.tendsto_law
    pairLaw h k := by simpa using! h.hasScore.tendsto_pairLaw k.hasScore
  }

end OAI.NumberTheory.Langlands.GaloisReciprocity.Gr
