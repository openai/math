module

public import OAI.NumberTheory.Langlands.RankLipScore
public import OAI.NumberTheory.Langlands.ScoreSpace
import OAI.NumberTheory.Langlands.Score.GapIntegral

/-!
# Lipschitz bound of the flag map
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.RankLip

open Probability.Langlands

open _root_.MeasureTheory
open scoped ENNReal
variable {L M : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
    [CompleteLattice M] [Ranked M] [CutOK M]
    (f : RankLip L M) {c : ℝ}

lemma sq_dist_mapScore2_le (hc : 0 ≤ c) (h : RankBound f c) (x y : Score2 L) :
    dist (f.mapScore2 x) (f.mapScore2 y) ^ 2 ≤ c * dist x y ^ 2 := by
  have call (x y : Score L) (s) :
      eCall ((f.mapScore x).diffLaw (f.mapScore y)) s ≤ ENNReal.ofReal c * eCall (x.diffLaw y) s := by
    rw [Score.eCall_diffLaw, Score.eCall_diffLaw, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun t => ?_
    dsimp only
    rw [← ENNReal.ofReal_mul hc, ge_mapScore, ge_mapScore]
    exact ENNReal.ofReal_le_ofReal (f.gap_le h _ _)
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ENNReal.ofReal_mul hc]
  change ENNReal.ofReal (Score.d2 _ _ ^ 2) ≤ _ * ENNReal.ofReal (Score.d2 _ _ ^ 2)
  rw [← Score.eMoment2_diffLaw_eq (f.mapScore2 x).l2 (f.mapScore2 y).l2,
      ← Score.eMoment2_diffLaw_eq x.l2 y.l2]

  rw [Score.eMoment2_diffLaw, Score.eMoment2_diffLaw, mul_left_comm (ENNReal.ofReal c) 2,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine mul_le_mul_right (lintegral_mono fun t => ?_) _
  dsimp only
  rw [mul_add]
  exact add_le_add (call _ _ _) (call _ _ _)

lemma lipschitz_mapScore2 (hc : 0 ≤ c) (h : RankBound f c) :
    LipschitzWith ⟨√c, Real.sqrt_nonneg _⟩ f.mapScore2 := by
  refine LipschitzWith.of_dist_le_mul (fun x y => ?_)
  change _ ≤ √c * _
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt hc]
  exact f.sq_dist_mapScore2_le hc h _ _

lemma continuous_mapScore2 : Continuous f.mapScore2 := by
  obtain ⟨c, hc, h⟩ := f.bound
  exact (f.lipschitz_mapScore2 hc h).continuous

end OAI.NumberTheory.Langlands.RankLip
