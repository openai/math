module

public import OAI.NumberTheory.Langlands.Score.ScoreDual
import OAI.NumberTheory.Langlands.RankedScoreGrid
import OAI.NumberTheory.Langlands.Score.ScoreFiniteOps

/-!
# Dual scores and addition
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Score

open OrderDual MeasureTheory

variable {L : Type*} [CompleteLattice L]

theorem FiniteStep.dual {F : Score L} (hf : F.FiniteStep) : F.dual.FiniteStep :=
  ((finiteStep_iff_gt.mp hf).image toDual).subset <| by
    rintro _ ⟨t,rfl⟩
    exact ⟨_,⟨-t,rfl⟩,rfl⟩

variable [Ranked L] [CutOK L] (F G : Score L)

theorem law_dual : F.dual.law = F.law.map Neg.neg := by
  rw [(F.dual.realizes_fst F.dual).law, (F.realizes_fst F).law, law_pairGrid, law_pairGrid,
    pairLaw_dual, Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

theorem L1.dual {F : Score L} (hf : F.L1) : F.dual.L1 := by
  rw [L1, law_dual, integrable_map_measure (by fun_prop) (by fun_prop)]
  exact (show Integrable id F.law from hf).neg

theorem L2.dual {F : Score L} (hf : F.L2) : F.dual.L2 := by
  rw [L2, law_dual, integrable_map_measure (by fun_prop) (by fun_prop)]
  simp only [Function.comp_def, neg_sq]
  exact hf

@[simp] theorem mean_dual : F.dual.mean = -F.mean := by
  rw [mean, mean, law_dual, integral_map (by fun_prop) (by fun_prop), integral_neg]

theorem dual_add : (F + G).dual = F.dual + G.dual := by
  have hle : F.dual + G.dual ≤ (F + G).dual := by
    rw [le_iff_gt]
    intro t
    rw [gt_add,gt_dual]
    refine iSup₂_le fun p hp => ?_
    rw [ge_dual,ge_dual,← toDual_sup]
    change (F + G).ge (-t) ≤ _
    refine ((F + G).ge_le_gt (show -p.1 + -p.2 < -t by linarith)).trans ?_
    rw [gt_add]
    refine iSup₂_le fun q hq => ?_
    rcases lt_or_ge (-p.1) q.1 with h|h
    · exact inf_le_left.trans ((F.ge_le_gt h).trans le_sup_left)
    · exact inf_le_right.trans ((G.ge_le_gt (by linarith)).trans le_sup_right)
  have hlaw : (F.dual + G.dual).law = (F + G).dual.law := by
    rw [law_dual, ((F.realizes_fst G).add (F.realizes_snd G)).law,
      ((F.dual.realizes_fst G.dual).add (F.dual.realizes_snd G.dual)).law,
      law_pairGrid, law_pairGrid, pairLaw_dual, Measure.map_map (by fun_prop) (by fun_prop),
      Measure.map_map (by fun_prop) (by fun_prop)]
    simp only [Function.comp_def, Prod.fst_neg, Prod.snd_neg, neg_add]
  symm
  apply Score.ext
  funext t
  exact eq_of_le_of_rk_ge (hle t) (by rw [← law_real_Ici, ← law_real_Ici, hlaw])

end OAI.NumberTheory.Langlands.Score
