module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Chamber
public import OAI.NumberTheory.Langlands.ScoreTensorGrid
import OAI.NumberTheory.Langlands.Biscore.BiscoreLaw

/-!
# Bell scores
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Table

open ProbabilityTheory MeasureTheory

variable {L M N : Type}
  [CompleteLattice L] [Ranked L] [CutOK L]
  [CompleteLattice M] [Ranked M] [CutOK M]
  [CompleteLattice N] [Ranked N] [CutOK N]
variable {F : Score L} {G : Score M} {q r : ℝ}

namespace Bell

lemma map (f : RankHom L M) (h : Bell F q) : Bell (f.mapScore F) q := by
  refine ⟨h.1, ?_⟩
  rw [f.law_mapScore, h.2, smul_smul, ← ENNReal.ofReal_mul f.scale_nonneg, ← f.rk_apply]
  simp

lemma scale (h : Bell F q) {a : ℝ} (ha : 0 ≤ a) : Bell (F.scale a) (a^2 * q) := by
  refine ⟨mul_nonneg (sq_nonneg _) h.1, ?_⟩
  rw [(F.realizes.scale ha).law, F.law_grid, h.2,
    Measure.map_smul _ (f := fun ω => a * ω) (measurable_const.mul measurable_id).aemeasurable,
    gaussianReal_map_const_mul, Real.toNNReal_mul (sq_nonneg _), mul_zero]

  have he : (a^2).toNNReal = ⟨a^2,sq_nonneg _⟩ :=
    NNReal.eq (Real.coe_toNNReal _ (sq_nonneg _))
  rw [he]
  rfl

lemma tensor (T : IndepPair L M N) (l : rk (⊤ : L) = 1) (m : rk (⊤ : M) = 1)
    (h : Bell F q) (k : Bell G r) : Bell (T.tensor F G) (q + r) := by
  refine ⟨add_nonneg h.1 k.1, ?_⟩
  rw [T.law_tensor, T.rk_top, h.2, k.2, l, m, Real.toNNReal_add h.1 k.1]
  simp only [mul_one, ENNReal.ofReal_one, one_smul]
  exact gaussianReal_conv_gaussianReal.trans (by rw [add_zero])

lemma neg {P : Biscore L} (h : Bell P.pos q) : Bell P.neg q := by
  refine ⟨h.1, ?_⟩
  rw [P.neg_law, h.2,
    Measure.map_smul _ (f := fun ω : ℝ => -ω) measurable_neg.aemeasurable,
    gaussianReal_map_neg, neg_zero]

lemma zero : Bell (0 : Score L) 0 := by
  let T := (0 : Score L).grid
  refine ⟨le_rfl, ?_⟩
  rw [T.realizes_zero.law, Real.toNNReal_zero, gaussianReal_zero_var, Measure.map_const,
    ← T.total, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

lemma eq_zero (h : Bell F 0) : F = 0 := by
  apply (F.realizes.eq_iff F.grid.realizes_zero).mpr
  rw [F.law_grid, h.2, Real.toNNReal_zero, gaussianReal_zero_var]
  apply ae_iff.mpr
  simp

end Bell

end OAI.NumberTheory.Langlands.GaloisReciprocity.Table
