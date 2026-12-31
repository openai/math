module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Bell
import OAI.NumberTheory.Langlands.Biscore.BiscoreOps

/-!
# Nondegenerate Bell has no jumps
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Table

open MeasureTheory ProbabilityTheory

variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L] {P : Biscore L} {v : ℝ}

lemma Bell.gt {F : Score L} (h : Bell F v) (hv : 0 < v) (z) :
    F.gt z = F.ge z := by
  have : NullSingletonClass (gaussianReal 0 v.toNNReal) :=
    nullSingletonClass_gaussianReal (Real.toNNReal_pos.mpr hv).ne'
  refine eq_of_le_of_rk_ge (F.gt_le_ge z) ?_
  rw [← F.law_real_Ici, ← F.law_real_Ioi, h.2, measureReal_def, measureReal_def,
    Measure.smul_apply, Measure.smul_apply, measure_congr Ioi_ae_eq_Ici]

lemma Bell.compl (h : Bell P.pos v) (hv : 0 < v) (z) :
    IsCompl (P.pos.ge z) (P.neg.ge (-z)) := by
  rw [← h.neg.gt hv]
  exact P.isCompl z

lemma Bell.splits (h : Bell P.pos v) (hv : 0 < v) {x} (hx : P.Splits x) (z) :
    x ⊓ P.pos.ge z ⊔ x ⊓ P.neg.ge (-z) = x := by
  rw [← h.neg.gt hv]
  exact hx z

end OAI.NumberTheory.Langlands.GaloisReciprocity.Table
