module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Tangents on an interval

Analysis steps for the cost bound: integrable derivatives from monotonicity;
rank derivative from supporting slope. We integrate on a threshold interval
(0,1) and keep the derivatives with respect to width `t*c`.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Furnace

open MeasureTheory Set Filter Topology

private theorem stretch {f : ℝ → ℝ} {c t y : ℝ} (hc : 0 < c)
    (h : HasDerivAt (fun x => f (x * c)) y t) :
    HasDerivAt f (y / c) (t * c) := by
  have d : HasDerivAt (fun x : ℝ => x / c) (1 / c) (t * c) :=
    (hasDerivAt_id' _).div_const _
  have h' : HasDerivAt (fun x => f (x * c)) y ((fun x => x / c) (t * c)) := by
    simpa [hc.ne'] using h
  have := h'.comp (h := fun x => x / c) (t * c) d
  simpa only [Function.comp_def, div_mul_cancel₀ _ hc.ne', mul_one_div] using this

theorem tangent_slope {f k : ℝ → ℝ} {c : ℝ} (hc : 0 < c) (hk : ∀ t, 0 ≤ k t)
    (h : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ w : ℝ, 0 < w →
      f w ≤ f (t * c) + (w - t * c) * k t) :
    ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1), HasDerivAt f (k t) (t * c) := by
  have hm : MonotoneOn (fun x => f (x * c)) (Ioo 0 1) := by
    intro v hv t ht hvt
    exact (h t ht _ (mul_pos hv.1 hc)).trans
      (add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (mul_le_mul_of_nonneg_right hvt hc.le)) (hk t)))
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hm.ae_differentiableWithinAt_of_mem] with t hd ht
  have hd' := (hd ht).differentiableAt (Ioo_mem_nhds ht.1 ht.2)
  have d := stretch hc hd'.hasDerivAt
  have hm : IsLocalMax (fun w => f w - w * k t) (t * c) := by
    filter_upwards [lt_mem_nhds (mul_pos ht.1 hc)] with w hw
    linarith [h t ht w hw]
  have e := hm.hasDerivAt_eq_zero (d.sub ((hasDerivAt_id' _).mul_const _))
  rw [one_mul, sub_eq_zero] at e
  rwa [← e]

theorem cost_derivative {H : ℝ → ℝ} {c ε : ℝ} (hc : 0 < c)
    (hm : MonotoneOn H (Icc 0 c)) (hn : 0 ≤ H 0) (he : H c ≤ ε) :
    ∃ b : ℝ → ℝ, IntegrableOn b (Ioo 0 1) ∧
      (∫ t in Ioo (0 : ℝ) 1, b t) ≤ ε / c ∧
      ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1), 0 ≤ b t ∧ HasDerivAt H (b t) (t * c) := by
  let g := fun t => H (t * c)
  have h : ∀ t ∈ Icc (0 : ℝ) 1, t * c ∈ Icc 0 c :=
    fun t ht => ⟨mul_nonneg ht.1 hc.le, mul_le_of_le_one_left hc.le ht.2⟩
  have hg : MonotoneOn g (Icc 0 1) :=
    fun _ hx _ hy hxy => hm (h _ hx) (h _ hy) (mul_le_mul_of_nonneg_right hxy hc.le)
  have he' : g 1 - g 0 ≤ ε := by
    simp only [g, one_mul, zero_mul]
    exact (sub_le_self _ hn).trans he
  have he'' : 0 ≤ g 1 - g 0 :=
    sub_nonneg.mpr (hg (by simp) (by simp) zero_le_one)
  have hg' : MonotoneOn g (uIcc 0 1) := by rwa [uIcc_of_le zero_le_one]
  refine ⟨fun t => deriv g t / c, ?_, ?_, ?_⟩
  · exact ((hg'.intervalIntegrable_deriv.1).mono_set Ioo_subset_Ioc_self).div_const _
  · have he := hg'.intervalIntegral_deriv_mem_uIcc
    rw [uIcc_of_le he''] at he
    rw [integral_div, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one]
    exact div_le_div_of_nonneg_right (he.2.trans he') hc.le
  · rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hg.ae_differentiableWithinAt_of_mem] with t hd ht
    have nh := Icc_mem_nhds ht.1 ht.2
    have hd' := (hd (mem_of_mem_nhds nh)).differentiableAt nh
    refine ⟨div_nonneg ?_ hc.le, stretch hc hd'.hasDerivAt⟩
    rw [← derivWithin_of_mem_nhds nh]
    exact hg.derivWithin_nonneg

end OAI.NumberTheory.Langlands.GaloisReciprocity.Furnace
