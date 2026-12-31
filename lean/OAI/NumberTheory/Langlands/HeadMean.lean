module

public import OAI.NumberTheory.Langlands.BiproductWidth
public import OAI.NumberTheory.Langlands.BiproShare

import OAI.NumberTheory.Langlands.Score.WidthSupport
import OAI.NumberTheory.Langlands.Score.Bounds

/-! # Head means: width as a weighted sum -/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands

namespace Score

open MeasureTheory Filter

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]

lemma InRange.abs_nmean_le {F : Score L} {a : ℝ} (h : F.InRange (-a) a)
    (ha : 0 ≤ a) : |F.nmean| ≤ a := by
  rw [nmean, abs_div, abs_of_nonneg (rk_nonneg _)]
  rcases (rk_nonneg (⊤ : L)).eq_or_lt with hr|hr
  · rwa [← hr, div_zero]
  rw [div_le_iff₀ hr]
  have := norm_integral_le_of_norm_le_const
    (μ := F.law) (f := fun x => x) (C := a) (by
      filter_upwards [ae_mem_iff.mpr h] with x hx
      exact abs_le.mpr hx)
  simpa only [mean, Real.norm_eq_abs, law_real_univ, mul_comm _ a] using this

end Score

variable {C : Ac} [Abel C] [Measured C] {I : Type*}

lemma bipro.sum_share_le_one [Fintype I] (X : I → C) :
    ∑ i, share X i ≤ 1 := by
  rcases ((len C).nonneg (bipro X)).eq_or_lt with h|h
  · simp [share, ← h]
  exact (sum_share h).le

namespace Score

variable [LengthComplete C] {X : I → C}

section
variable [Finite I] {F : Score (Sb (bipro X))}

@[expose] def headMean (F : Score (Sb (bipro X))) (o : LinearOrder I) (i : I) :=
  (F.head o i).nmean

lemma InRange.head {a b : ℝ} (h : F.InRange a b) (o : LinearOrder I) (i : I) :
    (F.head o i).InRange a b := by
  rw [InRange, ← ge_eq_top, ← gt_eq_bot] at *
  rw [ge_head, gt_head, h.1, h.2, Sb.head_bot, Sb.head_top]
  exact ⟨rfl,rfl⟩

lemma InRange.abs_headMean_le {a : ℝ} (h : F.InRange (-a) a) (ha : 0 ≤ a)
    (o : LinearOrder I) (i : I) :
    |F.headMean o i| ≤ a :=
  (h.head o i).abs_nmean_le ha

lemma share_mul_headMean (F : Score (Sb (bipro X))) (o : LinearOrder I) (i : I) :
    bipro.share X i * F.headMean o i = F.support o i := by
  rw [headMean, bipro.share, div_mul_eq_mul_div, ← Sb.rk_top (X i), rk_mul_nmean]
  rfl

end

variable [Fintype I] {F : Score (Sb (bipro X))}

lemma sum_headMean (h : F.L1) (o : LinearOrder I) :
    ∑ i, bipro.share X i * F.headMean o i = F.nmean := by
  simp_rw [share_mul_headMean, sum_support h]

lemma le_width_headMean (h : F.L2) (o p : LinearOrder I) (x : I → ℝ) :
    ∑ i, bipro.share X i * (x i * (F.headMean p i - F.headMean o i)) ≤ F.width x := by
  simp_rw [mul_left_comm (bipro.share ..) (x _), mul_sub (bipro.share ..), share_mul_headMean]
  exact le_width h ..

lemma exists_width_eq_headMean (x : I → ℝ) :
    ∃ o p : LinearOrder I, ∀ F : Score (Sb (bipro X)), F.L2 →
      F.width x = ∑ i, bipro.share X i * (x i * (F.headMean p i - F.headMean o i)) := by
  simp_rw [mul_left_comm (bipro.share ..) (x _), mul_sub (bipro.share ..), share_mul_headMean]
  exact exists_width_eq x

end OAI.NumberTheory.Langlands.Score
