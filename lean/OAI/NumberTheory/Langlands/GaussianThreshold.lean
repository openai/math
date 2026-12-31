module

public import OAI.NumberTheory.Langlands.Score2.Gaussian
public import OAI.NumberTheory.Langlands.ProxDefs
import OAI.NumberTheory.Langlands.Score2.ScoreGeneration
import OAI.NumberTheory.Langlands.Degree.Prox
import OAI.NumberTheory.Langlands.ScoreComplete

/-!
# Cost of a Gaussian threshold

Abstract form of P4 heat:level (also in P1). We use only lower semicontinuity,
a proximal supporting functional sharp at the proxAt and its cuts,
and joint Gaussianity with each proxAt. For the upper bound we compute
at levels of proximal scores (where this functional is sharp), then
take a limit — no layer integration here.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]

namespace IsCutProx

open Geometry.Langlands

variable {f : Score2 L → EReal} {t : ℝ} {x y : Score2 L}

open Score2

lemma gaussian_lower (h : IsCutProx f t x y) (ht : 0 < t)
    (hg : IsGaussian (x.pairLaw y)) (hx : x.mean = 0) (hy : y.mean = 0) (s : ℝ) :
    ↑(gaussianPDFReal 0 (dist x 0 ^ 2).toNNReal s) * (proxDrop t x y : EReal)
      ≤ f (ind (x.ge s)) := by
  have gx := isGaussian_pairLaw_self (isGaussian_law_of_pair hg)
  apply le_trans _ (h.le _)
  rw [pairing_comm, pairing_comm y, pairing_ind_ge gx hx hx,
    pairing_ind_ge hg hx hy, ← mul_sub, ← EReal.coe_mul, EReal.coe_le_coe_iff,
    mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (gaussianPDFReal_nonneg ..)
  rw [proxDrop, ← div_div, pairing_self, pairing]
  exact div_le_div_of_nonneg_right (by linear_combination sq_nonneg (dist x y) / 2) ht.le

lemma gaussian_eq (h : IsCutProx f t x y)
    (hg : IsGaussian (x.pairLaw y)) (hx : x.mean = 0) (hy : y.mean = 0) (s : ℝ) :
    f (ind (y.ge s)) = ↑(gaussianPDFReal 0 (dist y 0 ^ 2).toNNReal s) * f y := by
  have hg' := isGaussian_pairLaw_symm hg
  have gy := isGaussian_pairLaw_self (isGaussian_law_of_pair hg')
  rw [h.eq_ge s, h.eq, pairing_comm, pairing_comm y, pairing_ind_ge hg' hy hx,
    pairing_ind_ge gy hy hy, ← mul_sub, mul_div_assoc, EReal.coe_mul, pairing_comm y x]

lemma tendsto_ind_ge {ι : Type*} {l : Filter ι} {u : ι → Score2 L}
    (hu : Tendsto u l (𝓝 x)) {s : ℝ} (hs : x.ge s = x.gt s) :
    Tendsto (fun i ↦ ind ((u i).ge s)) l (𝓝 (ind (x.ge s))) := by
  let := Ranked.metricSpace L
  have k := tendsto_iff_dist_tendsto_zero.mp (tendsto_ge hu hs)
  simp_rw [dist_eq_rdist, ← sq_dist_ind] at k
  exact tendsto_iff_dist_tendsto_zero.mpr (by simpa [Real.sqrt_sq dist_nonneg] using k.sqrt)

private lemma continuous_pdf (s : ℝ) {a : ℝ} (ha : 0 < a) :
    ContinuousAt (fun b : ℝ ↦ gaussianPDFReal 0 (b^2).toNNReal s) a := by
  simp only [gaussianPDFReal, Real.coe_toNNReal _ (sq_nonneg _)]
  fun_prop (disch := positivity)

/-- Threshold cost formula. -/
theorem gaussian_threshold (hf : LowerSemicontinuous f)
    {u : ℝ → Score2 L} (h : ∀ t, 0 < t → IsCutProx f t x (u t))
    (hg : ∀ t, 0 < t → IsGaussian (x.pairLaw (u t)))
    (hx : x.mean = 0) (hu : ∀ t, 0 < t → (u t).mean = 0) (hp : 0 < dist x 0) (s : ℝ) :
    f (ind (x.ge s)) = ↑(gaussianPDFReal 0 (dist x 0 ^ 2).toNNReal s) * f x := by
  have h' (t) (ht) := (h t ht).toIsProxSupport
  have hd := IsProxSupport.tendsto_proxDrop h' hf
  let φ (z : Score2 L) := gaussianPDFReal 0 (dist z 0 ^ 2).toNNReal s

  have hv : 0 < φ x := gaussianPDFReal_pos _ _ _ (by positivity)
  have k : ∀ a : ℝ → ℝ, Tendsto a (𝓝[>] 0) (𝓝 (φ x)) →
      Tendsto (fun t ↦ (a t : EReal) * ↑(proxDrop t x (u t))) (𝓝[>] 0) (𝓝 (↑(φ x) * f x)) :=
    fun a ha ↦ EReal.Tendsto.mul (EReal.tendsto_coe.mpr ha) hd
      (.inl (EReal.coe_ne_zero.mpr hv.ne')) (.inl (EReal.coe_ne_zero.mpr hv.ne'))
      (by simp) (by simp)
  apply le_antisymm
  · by_cases he : f x = ⊤
    · rw [he, EReal.coe_mul_top_of_pos hv]; exact le_top
    have ht := IsProxSupport.tendsto_of_finite h' he
    have ha := k (fun t ↦ φ (u t)) ((continuous_pdf s hp).tendsto.comp
      (ht.dist tendsto_const_nhds))
    have hz := tendsto_ind_ge ht (ge_eq_gt_of_gaussian (isGaussian_law_of_pair
      (hg 1 zero_lt_one)) hx hp s)
    refine hf.isClosed_epigraph.mem_of_tendsto (hz.prodMk_nhds ha) ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact ((h t ht).gaussian_eq (hg t ht) hx (hu t ht) s).le.trans
      (mul_le_mul_of_nonneg_left ((h' t ht).le_proxDrop (le_of_lt ht))
        (EReal.coe_nonneg.mpr (gaussianPDFReal_nonneg ..)))
  · refine le_of_tendsto (k _ tendsto_const_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (h t ht).gaussian_lower ht (hg t ht) hx (hu t ht) s

end IsCutProx

namespace Degree

variable (D : Degree L)

/-- Threshold formula for a Gaussian score with its family of proximal points. -/
theorem gaussian_threshold (hD : D.hn.L2) (h0 : D.total = 0)
    {x : Score2 L} (hx : x.mean = 0)
    (hg : ∀ t, 0 < t → IsGaussian (x.pairLaw (D.proxAt t x))) (s : ℝ) :
    D (x.ge s) = ↑(gaussianPDFReal 0 (dist x 0 ^ 2).toNNReal s) * D.lovasz x := by
  apply neg_injective
  rw [← cost_ind, ← mul_neg, ← cost]
  by_cases he : x = 0
  · subst x
    rw [cost_ind, cost_zero, mul_zero]
    have htop : D ⊤ = 0 := by rw [← coe_total, h0, EReal.coe_zero]
    change -D ((Score.constant 0).ge s) = 0
    rw [Score.ge_constant]
    split <;> simp [htop]
  exact IsCutProx.gaussian_threshold (D.lowerSemicontinuous_cost hD)
    (fun _ ht ↦ D.isCutProx hD ht x) hg hx
    (fun _ ht ↦ by rw [D.mean_proxAt hD ht.le, hx, h0, mul_zero, add_zero])
    (dist_pos.mpr he) s

end Degree
end OAI.NumberTheory.Langlands
