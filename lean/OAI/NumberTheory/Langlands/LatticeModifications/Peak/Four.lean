module

public import Mathlib.Analysis.Complex.Basic

/-!
# Variation across finitely many colors
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak


variable {ι : Type*} {s : Finset ι} {b : ℝ}

lemma twice_sum (f : ι → ℝ) (h : ∀ t ⊆ s, |∑ i ∈ t, f i| ≤ b) :
    ∑ i ∈ s, |f i| ≤ 2 * b := by
  rw [two_mul,← Finset.sum_filter_add_sum_filter_not s (fun i => 0 ≤ f i)]
  apply add_le_add
  · refine le_trans ?_ ((le_abs_self _).trans (h _ (Finset.filter_subset (fun i => 0 ≤ f i) s)))
    exact Finset.sum_le_sum fun i hi => (abs_of_nonneg (Finset.mem_filter.mp hi).2).le
  · refine le_trans ?_ ((neg_le_abs _).trans (h _ (Finset.filter_subset (fun i => ¬0 ≤ f i) s)))
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun i hi => (abs_of_neg (not_le.mp (Finset.mem_filter.mp hi).2)).le

lemma four_sum (f : ι → ℂ) (h : ∀ t ⊆ s, ‖∑ i ∈ t, f i‖ ≤ b) :
    ∑ i ∈ s, ‖f i‖ ≤ 4 * b := by
  refine (Finset.sum_le_sum fun _ _ => Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Finset.sum_add_distrib,show (4:ℝ)=2+2 by norm_num,add_mul]
  apply add_le_add
  · apply twice_sum
    intro t ht
    rw [← Complex.re_sum]
    exact (Complex.abs_re_le_norm _).trans (h t ht)
  · apply twice_sum
    intro t ht
    rw [← Complex.im_sum]
    exact (Complex.abs_im_le_norm _).trans (h t ht)

lemma four_weighted (f w : ι → ℂ) (h : ∀ t ⊆ s, ‖∑ i ∈ t, f i‖ ≤ b)
    {δ : ℝ} (hδ : 0 ≤ δ) (hw : ∀ i ∈ s, ‖w i‖ ≤ δ) :
    ‖∑ i ∈ s, w i * f i‖ ≤ δ * (4 * b) := by
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left (four_sum f h) hδ))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hw i hi) (norm_nonneg _)

end OAI.NumberTheory.Langlands.LatticeModifications.Peak
