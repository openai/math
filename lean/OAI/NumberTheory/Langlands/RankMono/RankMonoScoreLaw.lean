module

public import OAI.NumberTheory.Langlands.RankMono.RankMonoScore
public import OAI.NumberTheory.Langlands.ScoreLaw
import OAI.NumberTheory.Langlands.Score.RankedLaw

/-!
# Law under a grading

Defines action on L² score spaces.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace OAI.NumberTheory.Langlands.RankMono

variable {L M : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
  [CompleteLattice M] [Ranked M] [CutOK M]
  (f : RankMono L M)

theorem law_mapScore (F : Score L) :
    (f.mapScore F).law = NNReal.mk f.scale f.scale_nonneg • F.law := by
  refine Score.law_unique _ ⟨inferInstance, fun t => ?_⟩
  rw [measureReal_nnreal_smul_apply, Score.law_real_Ici, ge_mapScore, rk_apply]
  rfl

theorem mean_mapScore (F : Score L) :
    (f.mapScore F).mean = f.scale * F.mean := by
  rw [Score.mean, law_mapScore, integral_smul_nnreal_measure]
  rfl

theorem l1_mapScore {F : Score L} (h : F.L1) : (f.mapScore F).L1 := by
  rw [Score.L1, law_mapScore]
  exact Integrable.smul_measure_nnreal h

theorem l2_mapScore {F : Score L} (h : F.L2) : (f.mapScore F).L2 := by
  rw [Score.L2, law_mapScore]
  exact Integrable.smul_measure_nnreal h

/-- Action of a grading on L² flags. -/
def mapScore2 (F : Score2 L) : Score2 M where
  toScore := f.mapScore F
  l2 := f.l2_mapScore F.l2

variable (F : Score2 L)

@[simp] theorem toScore_mapScore2 :
    (f.mapScore2 F).toScore = f.mapScore F := rfl

@[simp] theorem mapScore2_id : (id L).mapScore2 F = F := rfl

@[simp] theorem mapScore2_comp {N : Type*} [CompleteLattice N] [Ranked N] [CutOK N]
    (g : RankMono M N) :
    (g.comp f).mapScore2 F = g.mapScore2 (f.mapScore2 F) := rfl

theorem monotone_mapScore2 : Monotone f.mapScore2 := fun _ _ h => f.monotone_mapScore h

end OAI.NumberTheory.Langlands.RankMono
