module

public import OAI.NumberTheory.Langlands.RankMono.RankMonoScoreLaw
import OAI.NumberTheory.Langlands.RankedScoreGrid

/-!
# When grading is exact

Addition is preserved on a pair of flags if intersections of their cuts are preserved.
One inequality uses only monotonicity and the intersection hypothesis; equality
follows since the joint law agrees up to scaling.
-/

public section

noncomputable section

open MeasureTheory

namespace OAI.NumberTheory.Langlands.RankMono

variable {L M : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
  [CompleteLattice M] [Ranked M] [CutOK M]
  (f : RankMono L M) {F G : Score L}
  (h : ∀ s t, f (F.ge s ⊓ G.ge t) = f (F.ge s) ⊓ f (G.ge t))

include h in
theorem pairLaw_mapScore :
    (f.mapScore F).pairLaw (f.mapScore G) =
      NNReal.mk f.scale f.scale_nonneg • F.pairLaw G := by
  refine Score.pairLaw_unique _ _ ⟨inferInstance, fun s t => ?_⟩
  rw [measureReal_nnreal_smul_apply, Score.pairLaw_real_Ici_prod_Ici, ge_mapScore,
    ge_mapScore, ← h, rk_apply]
  rfl

private theorem addLaw (A B : Score L) :
    (A + B).law = (A.pairLaw B).map (fun p => p.1 + p.2) := by
  rw [((A.realizes_fst B).add (A.realizes_snd B)).law, Score.law_pairGrid]

include h in
theorem mapScore_add :
    f.mapScore (F + G) = f.mapScore F + f.mapScore G := by
  have he : (f.mapScore (F + G)).law = (f.mapScore F + f.mapScore G).law := by
    rw [law_mapScore, addLaw, addLaw, f.pairLaw_mapScore h, Measure.map_smul _ (by fun_prop)]
  symm
  refine Score.ext_gt fun t => eq_of_le_of_rk_ge ?_ ?_
  · rw [gt_mapScore, Score.gt_add, Score.gt_add]
    refine iSup₂_le fun p hp => ?_
    rw [ge_mapScore, ge_mapScore, ← h]
    exact f.monotone (le_iSup₂_of_le p hp le_rfl)
  · rw [← Score.law_real_Ioi, ← Score.law_real_Ioi, he]

include h in
theorem pair_mapScore :
    (f.mapScore F).pair (f.mapScore G) = f.scale * F.pair G := by
  rw [Score.pair, f.pairLaw_mapScore h, integral_smul_nnreal_measure]
  rfl

end OAI.NumberTheory.Langlands.RankMono
